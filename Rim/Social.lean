namespace Rim.Social

abbrev UserId := Nat
abbrev Key := UserId × UserId

def pair (a b : UserId) : Key := (min a b, max a b)

theorem pair_swap (a b : UserId) : pair a b = pair b a := by
  simp [pair, Nat.min_comm, Nat.max_comm]

def put {K V : Type} [DecidableEq K] (table : K → V) (key : K) (value : V) (k : K) : V :=
  if k = key then value else table k

inductive Reason where
  | unknownProfile | duplicateProfile | emptyText | sameProfile | blocked
  | alreadyPending | alreadyFriends | staleRequest | wrongRequest | notFriends
  deriving DecidableEq, Repr

inductive Phase where
  | idle
  | pending (sender recipient : UserId)
  | friends
  deriving DecidableEq, Repr

structure Slot where
  generation : Nat := 0
  phase : Phase := .idle
  deriving DecidableEq, Repr, Inhabited

inductive FriendshipAct where
  | request | accept (generation : Nat) | withdraw (generation : Nat)
  | decline (generation : Nat) | unfriend
  deriving Repr

/-- Every reply names the pending request, including its direction and generation. -/
def Slot.resolve (s : Slot) (sender recipient generation : Nat) (next : Phase) :
    Except Reason Slot :=
  if generation ≠ s.generation then .error .staleRequest
  else if s.phase = .pending sender recipient then .ok { s with phase := next }
  else .error .wrongRequest

def Slot.change (s : Slot) (actor peer : UserId) : FriendshipAct → Except Reason Slot
  | .request => match s.phase with
    | .idle => .ok ⟨s.generation + 1, .pending actor peer⟩
    | .pending .. => .error .alreadyPending
    | .friends => .error .alreadyFriends
  | .accept g => s.resolve peer actor g .friends
  | .withdraw g => s.resolve actor peer g .idle
  | .decline g => s.resolve peer actor g .idle
  | .unfriend =>
    if s.phase = .friends then .ok { s with phase := .idle } else .error .notFriends

inductive Audience where
  | publicPost | friendsOnly
  deriving DecidableEq, Repr

structure Post where
  sequence : Nat
  author : UserId
  audience : Audience
  body : String
  deriving DecidableEq, Repr

def Newer (p q : Post) : Prop := q.sequence < p.sequence

structure Timeline where
  posts : List Post
  ordered : posts.Pairwise Newer
  bounded : ∀ p ∈ posts, p.sequence ≤ posts.length

def Timeline.empty : Timeline := ⟨[], by simp, by simp⟩

/-- Sequence numbers are logical commit times in this single-process model. -/
def Timeline.publish (t : Timeline) (author : UserId) (audience : Audience) (body : String) :
    Timeline :=
  let post : Post := ⟨t.posts.length + 1, author, audience, body⟩
  { posts := post :: t.posts
    ordered := List.pairwise_cons.mpr ⟨fun p hp => Nat.lt_succ_of_le (t.bounded p hp), t.ordered⟩
    bounded := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | old
      · exact Nat.le_refl _
      · exact Nat.le_trans (t.bounded p old) (Nat.le_succ _) }

structure State where
  profiles : UserId → Option String := fun _ => none
  following : Key → Bool := fun _ => false
  blocks : Key → Bool := fun _ => false
  bonds : Key → Slot := fun _ => {}
  timeline : Timeline := .empty

def State.blockedBetween (s : State) (a b : UserId) : Bool :=
  s.blocks (a, b) || s.blocks (b, a)

def State.areFriends (s : State) (a b : UserId) : Bool :=
  (s.bonds (pair a b)).phase == .friends

def State.canRead (s : State) (viewer : UserId) (p : Post) : Bool :=
  (s.profiles viewer).isSome && !s.blockedBetween viewer p.author &&
    (viewer == p.author || p.audience == .publicPost || s.areFriends viewer p.author)

def State.inFeed (s : State) (viewer : UserId) (p : Post) : Bool :=
  s.canRead viewer p &&
    (viewer == p.author || s.following (viewer, p.author) || s.areFriends viewer p.author)

def State.feed (s : State) (viewer : UserId) : List Post :=
  s.timeline.posts.filter (s.inFeed viewer)

def State.readPost? (s : State) (viewer sequence : Nat) : Option Post :=
  s.timeline.posts.find? (fun p => p.sequence == sequence && s.canRead viewer p)

inductive ConnectionAct where
  | follow | unfollow | block | unblock | friendship (act : FriendshipAct)
  deriving Repr

inductive Command where
  | profile (actor : UserId) (name : String)
  | connect (actor peer : UserId) (act : ConnectionAct)
  | publish (actor : UserId) (audience : Audience) (body : String)
  deriving Repr

def State.pairError (s : State) (actor peer : UserId) : Option Reason :=
  if (s.profiles actor).isNone || (s.profiles peer).isNone then some .unknownProfile
  else if actor = peer then some .sameProfile else none

def State.connect (s : State) (actor peer : UserId) (act : ConnectionAct) : Except Reason State :=
  let key := pair actor peer
  match s.pairError actor peer with
  | some reason => .error reason
  | none => match act with
    | .block => .ok { s with
        blocks := put s.blocks (actor, peer) true
        following := put (put s.following (actor, peer) false) (peer, actor) false
        bonds := put s.bonds key { s.bonds key with phase := .idle } }
    | .unblock => .ok { s with blocks := put s.blocks (actor, peer) false }
    | .unfollow => .ok { s with following := put s.following (actor, peer) false }
    | .follow =>
      if s.blockedBetween actor peer then .error .blocked
      else .ok { s with following := put s.following (actor, peer) true }
    | .friendship action =>
      if s.blockedBetween actor peer then .error .blocked
      else do
        let next ← (s.bonds key).change actor peer action
        return { s with bonds := put s.bonds key next }

def blank (text : String) : Bool := text.toList.all Char.isWhitespace

def State.apply (s : State) : Command → Except Reason State
  | .profile who name =>
    if (s.profiles who).isSome then .error .duplicateProfile
    else if blank name then .error .emptyText
    else .ok { s with profiles := put s.profiles who (some name) }
  | .connect actor peer act => s.connect actor peer act
  | .publish who audience body =>
    if (s.profiles who).isNone then .error .unknownProfile
    else if blank body then .error .emptyText
    else .ok { s with timeline := s.timeline.publish who audience body }

structure Reply where
  state : State
  error : Option Reason

/-- The command boundary used by the executable. A rejection returns the input state. -/
def execute (s : State) (cmd : Command) : Reply :=
  match s.apply cmd with
  | .ok t => ⟨t, none⟩
  | .error e => ⟨s, some e⟩

end Rim.Social
