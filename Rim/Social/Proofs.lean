import Rim.Social

namespace Rim.Social

theorem rejection_preserves_state (h : s.apply cmd = .error reason) :
    (execute s cmd).state = s := by simp [execute, h]

theorem friendship_symmetric (s : State) (a b : UserId) :
    s.areFriends a b = s.areFriends b a := by
  simp only [State.areFriends, pair_swap a b]

theorem accept_iff (s : Slot) (actor peer g : Nat) (t : Slot) :
    s.change actor peer (.accept g) = .ok t ↔
      g = s.generation ∧ s.phase = .pending peer actor ∧ t = { s with phase := .friends } := by
  by_cases gen : g = s.generation <;> by_cases pending : s.phase = .pending peer actor <;>
    simp [Slot.change, Slot.resolve, gen, pending, eq_comm]

/-- Every friendship transition that establishes a new friendship is an
    acceptance by the recipient of the current request. -/
theorem establishes_only_by_accept {s t : Slot} {actor peer : Nat} {act : FriendshipAct}
    (ok : s.change actor peer act = .ok t) (before : s.phase ≠ .friends) (after : t.phase = .friends) :
    act = .accept s.generation ∧ s.phase = .pending peer actor := by
  cases act <;> grind [Slot.change, Slot.resolve]

/-- Opening a request records its direction and allocates a fresh local generation. -/
theorem request_from_idle (s : Slot) (idle : s.phase = .idle) (a b : Nat) :
    s.change a b .request = .ok ⟨s.generation + 1, .pending a b⟩ := by
  simp [Slot.change, idle]

theorem follow_is_unilateral {s : State} {a b : UserId}
    (valid : s.pairError a b = none) (unblocked : s.blockedBetween a b = false) (distinct : a ≠ b) :
    let reply := execute s (.connect a b .follow)
    reply.error = none ∧ reply.state.following (a, b) = true ∧
      reply.state.following (b, a) = s.following (b, a) ∧ reply.state.bonds = s.bonds := by
  simp [execute, State.apply, State.connect, valid, unblocked, put, distinct, Ne.symm distinct]

/-- A late acceptance at the actual command boundary is rejected. This fixes the
    entire returned state, including any newer pending request and both feeds. -/
theorem stale_accept_preserves_state {s : State} {actor peer g : Nat}
    (outdated : g ≠ (s.bonds (pair actor peer)).generation) :
    let reply := execute s (.connect actor peer (.friendship (.accept g)))
    reply.state = s ∧ reply.error.isSome = true := by
  cases hp : s.pairError actor peer <;> cases hb : s.blockedBetween actor peer <;>
    simp [execute, State.apply, State.connect, hp, hb, Slot.change, Slot.resolve, outdated,
      Bind.bind, Except.bind]

theorem Slot.change_monotone {s t : Slot} {actor peer : Nat} {act : FriendshipAct}
    (ok : s.change actor peer act = .ok t) : s.generation ≤ t.generation := by
  cases act <;> grind [Slot.change, Slot.resolve]

private theorem connect_monotone {s t : State} (k : Key) {actor peer : UserId} {act : ConnectionAct}
    (ok : s.connect actor peer act = .ok t) : (s.bonds k).generation ≤ (t.bonds k).generation := by
  cases hp : s.pairError actor peer with
  | some reason => simp [State.connect, hp] at ok
  | none =>
    cases act with
    | follow | unfollow | unblock =>
      grind [State.connect]
    | block =>
      simp [State.connect, hp] at ok
      subst t
      by_cases same : k = pair actor peer <;> simp [put, same]
    | friendship action =>
      cases hb : s.blockedBetween actor peer with
      | true => simp [State.connect, hp, hb] at ok
      | false =>
        cases hc : (s.bonds (pair actor peer)).change actor peer action with
        | error reason => simp [State.connect, hp, hb, hc, Bind.bind, Except.bind] at ok
        | ok next =>
          simp [State.connect, hp, hb, hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
          subst t
          by_cases same : k = pair actor peer
          · simpa [same, put] using Slot.change_monotone hc
          · simp [put, same]

theorem execute_monotone (s : State) (cmd : Command) (k : Key) :
    (s.bonds k).generation ≤ ((execute s cmd).state.bonds k).generation := by
  cases h : s.apply cmd with
  | error => simp [execute, h]
  | ok t =>
    simp only [execute, h]
    cases cmd with
    | profile | publish => grind [State.apply]
    | connect => exact connect_monotone k h

def runCommands (s : State) (commands : List Command) : State :=
  commands.foldl (fun state cmd => (execute state cmd).state) s

theorem trace_monotone (s : State) (commands : List Command) (k : Key) :
    (s.bonds k).generation ≤ ((runCommands s commands).bonds k).generation := by
  induction commands generalizing s with
  | nil => exact Nat.le_refl _
  | cons cmd rest ih => exact Nat.le_trans (execute_monotone s cmd k) (ih _)

theorem retired_accept_stays_rejected {s : State} {actor peer g : Nat}
    (old : g < (s.bonds (pair actor peer)).generation) (commands : List Command) :
    let later := runCommands s commands
    let reply := execute later (.connect actor peer (.friendship (.accept g)))
    reply.state = later ∧ reply.error.isSome = true :=
  stale_accept_preserves_state (Nat.ne_of_lt (Nat.lt_of_lt_of_le old (trace_monotone _ _ _)))

/-- A Boolean decision can be recovered from an observation exactly when it is
    constant on inputs that have the same observation. -/
theorem exact_decision_iff {Input View : Type} (observe : Input → View) (allowed : Input → Bool) :
    (∃ classify : View → Bool, ∀ i, classify (observe i) = allowed i) ↔
      ∀ i j, observe i = observe j → allowed i = allowed j := by
  constructor
  · rintro ⟨classify, correct⟩ i j same
    rw [← correct i, ← correct j, same]
  · intro consistent
    classical
    refine ⟨fun v => if h : ∃ i, observe i = v then allowed h.choose else false, fun i => ?_⟩
    dsimp only
    have witness : ∃ j, observe j = observe i := ⟨i, rfl⟩
    rw [dite_eq_left witness]
    exact consistent _ i witness.choose_spec

private theorem put_current {K V : Type} [DecidableEq K] (f : K → V) (k : K) :
    put f k (f k) = f := by
  funext j
  by_cases same : j = k <;> simp [put, same]

/-- Compute the post-command slot from the guards and the slot for this pair alone. -/
private def nextSlot (pairError : Option Reason) (blocked : Bool) (slot : Slot)
    (actor peer : UserId) (act : FriendshipAct) : Slot :=
  if pairError.isSome || blocked then slot
  else (slot.change actor peer act).toOption.getD slot

private theorem friendship_state (s : State) (a b : UserId) (act : FriendshipAct) :
    (execute s (.connect a b (.friendship act))).state =
      { s with bonds := put s.bonds (pair a b) (nextSlot (s.pairError a b)
          (s.blockedBetween a b) (s.bonds (pair a b)) a b act) } := by
  cases hp : s.pairError a b <;> cases hb : s.blockedBetween a b <;>
    cases hc : (s.bonds (pair a b)).change a b act <;>
    simp [execute, State.apply, State.connect, nextSlot, hp, hb, hc, put_current,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.toOption]

/-- Friendship commands on distinct unordered pairs can share a participant.
    Running them in either order gives the same complete state, including on rejection. -/
theorem distinct_friendships_commute (s : State) (a b c d : UserId) (x y : FriendshipAct)
    (distinct : pair a b ≠ pair c d) :
    runCommands s [.connect a b (.friendship x), .connect c d (.friendship y)] =
      runCommands s [.connect c d (.friendship y), .connect a b (.friendship x)] := by
  simp only [runCommands, List.foldl_cons, List.foldl_nil, friendship_state]
  congr 1
  funext k
  by_cases left : k = pair a b <;> by_cases right : k = pair c d <;>
    simp_all [put, State.pairError, State.blockedBetween]

theorem feed_membership (s : State) (viewer : UserId) (p : Post) :
    p ∈ s.feed viewer ↔ p ∈ s.timeline.posts ∧ s.inFeed viewer p = true := by
  simp [State.feed]

theorem feed_newest_first (s : State) (viewer : UserId) : (s.feed viewer).Pairwise Newer :=
  s.timeline.ordered.sublist (List.filter_sublist ..)

theorem direct_read_checks_visibility {s : State} {viewer seq : Nat} {p : Post}
    (found : s.readPost? viewer seq = some p) : p.sequence = seq ∧ s.canRead viewer p = true := by
  have hit := List.find?_some found
  simpa using hit

theorem blocking_severs_links {s : State} {a b : UserId}
    (valid : s.pairError a b = none) :
    let reply := execute s (.connect a b .block)
    reply.error = none ∧ reply.state.blockedBetween a b = true ∧
      reply.state.following (a, b) = false ∧ reply.state.following (b, a) = false ∧
      reply.state.bonds (pair a b) = { s.bonds (pair a b) with phase := .idle } := by
  simp [execute, State.apply, State.connect, valid, State.blockedBetween, put]

theorem blocked_post_excluded (s : State) (viewer : UserId) (p : Post)
    (blocked : s.blockedBetween viewer p.author = true) : p ∉ s.feed viewer := by
  simp [State.feed, State.inFeed, State.canRead, blocked]

theorem friends_only_requires_friendship (s : State) (viewer : UserId) (p : Post)
    (other : viewer ≠ p.author) (audience : p.audience = .friendsOnly)
    (noFriendship : s.areFriends viewer p.author = false) : p ∉ s.feed viewer := by
  simp [State.feed, State.inFeed, State.canRead, other, audience, noFriendship]

end Rim.Social
