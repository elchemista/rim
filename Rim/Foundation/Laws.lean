namespace Rim.Foundation

inductive Phase (Episode : Type) where
  | idle
  | pending (episode : Episode)
  | active (episode : Episode)
  deriving DecidableEq, Repr

def Phase.episode : Phase E → Option E
  | .idle => none
  | .pending e | .active e => some e

inductive Command (Key Episode : Type) where
  | propose (key : Key) (episode : Episode)
  | confirm (key : Key) (episode : Episode)
  | close (key : Key) (episode : Episode)
  deriving DecidableEq, Repr

def Command.key : Command K E → K
  | .propose k _ | .confirm k _ | .close k _ => k

/-- A deterministic protocol for addressed, confirmable episodes. A confirmation
    has passed any caller and transport checks at this boundary. A state type can
    carry additional application data or restrict the configurations under study. -/
structure EpisodeProtocol (State Key Episode : Type) where
  phase : State → Key → Phase Episode
  step : State → Command Key Episode → Option State

def EpisodeProtocol.execute (p : EpisodeProtocol S K E) (s : S) (cmd : Command K E) : S :=
  (p.step s cmd).getD s

def EpisodeProtocol.run (p : EpisodeProtocol S K E) (s : S) (cmds : List (Command K E)) : S :=
  cmds.foldl p.execute s

/-- The pending episode determines which confirmation succeeds. -/
def Individuation (p : EpisodeProtocol S K E) : Prop :=
  ∀ s k e, (∃ t, p.step s (.confirm k e) = some t) ↔ p.phase s k = .pending e

/-- Confirmation activates its episode and is the only act that introduces an active episode. -/
def Constitution (p : EpisodeProtocol S K E) : Prop :=
  (∀ s k e t, p.step s (.confirm k e) = some t → p.phase t k = .active e) ∧
  (∀ s cmd k e t, p.step s cmd = some t → p.phase s k ≠ .active e →
    p.phase t k = .active e → cmd = .confirm k e)

/-- Once an episode leaves its key, it cannot reappear in a later phase at that key. -/
def Continuity (p : EpisodeProtocol S K E) : Prop :=
  ∀ s cmd k e, (p.phase s k).episode = some e →
    (p.phase (p.execute s cmd) k).episode ≠ some e →
    ∀ tail, (p.phase (p.run (p.execute s cmd) tail) k).episode ≠ some e

/-- Commands on distinct keys commute at the level of final state. -/
def Composition (p : EpisodeProtocol S K E) : Prop :=
  ∀ s x y, x.key ≠ y.key → p.execute (p.execute s x) y = p.execute (p.execute s y) x

theorem continuity_of_retirement (p : EpisodeProtocol S K E)
    (retired : S → K → E → Prop)
    (permanent : ∀ s cmd k e, retired s k e → retired (p.execute s cmd) k e)
    (absent : ∀ s k e, retired s k e → (p.phase s k).episode ≠ some e)
    (recorded : ∀ s cmd k e, (p.phase s k).episode = some e →
      (p.phase (p.execute s cmd) k).episode ≠ some e → retired (p.execute s cmd) k e) :
    Continuity p := by
  have preserved (s : S) (tail : List (Command K E)) (k : K) (e : E)
      (old : retired s k e) : retired (p.run s tail) k e := by
    induction tail generalizing s with
    | nil => exact old
    | cons cmd rest ih => exact ih _ (permanent s cmd k e old)
  intro s cmd k e occupied departed tail
  exact absent _ k e (preserved _ tail k e (recorded s cmd k e occupied departed))

theorem retired_confirmation_rejected (p : EpisodeProtocol S K E)
    (individual : Individuation p) (continuous : Continuity p)
    {s : S} {cmd : Command K E} {k : K} {e : E}
    (occupied : (p.phase s k).episode = some e)
    (departed : (p.phase (p.execute s cmd) k).episode ≠ some e) (tail : List (Command K E)) :
    let later := p.run (p.execute s cmd) tail
    p.step later (.confirm k e) = none ∧ p.execute later (.confirm k e) = later := by
  dsimp only
  let later := p.run (p.execute s cmd) tail
  have absent := continuous s cmd k e occupied departed tail
  have rejected : p.step later (.confirm k e) = none := by
    cases h : p.step later (.confirm k e) with
    | none => rfl
    | some t =>
      have pending := (individual later k e).mp ⟨t, h⟩
      exact False.elim (absent (congrArg Phase.episode pending))
  refine ⟨rejected, ?_⟩
  change (p.step later (.confirm k e)).getD later = later
  simp [rejected]

/-- If the protocol can wait for an addressed episode, every correct confirmation
    encoding must distinguish it from every other episode at that key. -/
theorem confirmation_encoding_injective (p : EpisodeProtocol S K E)
    (individual : Individuation p) (k : K) (observe : E → Message)
    (available : ∀ e, ∃ s, p.phase s k = .pending e)
    (decideConfirmation : S → Message → Prop)
    (exactDecision : ∀ s e, decideConfirmation s (observe e) ↔
      ∃ t, p.step s (.confirm k e) = some t) :
    ∀ ⦃first second : E⦄, observe first = observe second → first = second := by
  intro first second indistinguishable
  obtain ⟨s, pending⟩ := available first
  have accepts := (exactDecision s first).mpr ((individual s k first).mpr pending)
  rw [indistinguishable] at accepts
  have other := (individual s k second).mp ((exactDecision s second).mp accepts)
  exact Phase.pending.inj (pending.symm.trans other)

inductive Law where
  | individuation | constitution | continuity | composition
  deriving DecidableEq, Repr

def Law.Holds (p : EpisodeProtocol S K E) : Law → Prop
  | .individuation => Individuation p
  | .constitution => Constitution p
  | .continuity => Continuity p
  | .composition => Composition p

def Valid (p : EpisodeProtocol S K E) : Prop := ∀ law : Law, law.Holds p

/-- Semantic entailment in the class of deterministic episode protocols. -/
def Entails (assumptions : Law → Prop) (conclusion : Law) : Prop :=
  ∀ (S K E : Type) (p : EpisodeProtocol S K E),
    (∀ law, assumptions law → law.Holds p) → conclusion.Holds p

theorem entails_iff_of_countermodels
    (counterexample : ∀ missing : Law, ∃ (S K E : Type) (p : EpisodeProtocol S K E),
      (∀ law, law ≠ missing → law.Holds p) ∧ ¬ missing.Holds p)
    (assumptions : Law → Prop) (conclusion : Law) :
    Entails assumptions conclusion ↔ assumptions conclusion := by
  constructor
  · intro implied
    apply Classical.byContradiction
    intro absent
    obtain ⟨S, K, E, p, rest, fails⟩ := counterexample conclusion
    exact fails (implied S K E p (fun law included =>
      rest law (fun same => absent (same ▸ included))))
  · intro included _ _ _ p holds
    exact holds conclusion included

end Rim.Foundation
