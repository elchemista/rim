namespace Rim.Foundation

/-- A deterministic protocol with a fixed set of commands, replies, and state observations.
    Rejected commands can be represented as replies with unchanged state. -/
structure Protocol (State : Type u) (Command : Type v) (Reply : Type w)
    (Observation : Type x) where
  step : State → Command → State × Reply
  observe : State → Observation

namespace Protocol

variable {State : Type u} {Command : Type v} {Reply : Type w} {Observation : Type x}
variable (p : Protocol State Command Reply Observation)

/-- All replies in order, together with the observation at the end of the trace. -/
def run : State → List Command → List Reply × Observation
  | state, [] => ([], p.observe state)
  | state, command :: rest =>
    let next := p.step state command
    let result := run next.1 rest
    (next.2 :: result.1, result.2)

/-- Even the empty continuation is a test of equivalence. -/
def Equivalent (left right : State) : Prop :=
  ∀ trace, p.run left trace = p.run right trace

def behavior : Setoid State where
  r := p.Equivalent
  iseqv := ⟨fun _ _ => rfl, fun h trace => (h trace).symm, fun h k trace => (h trace).trans (k trace)⟩

theorem equivalent_observation {left right : State} (h : p.Equivalent left right) :
    p.observe left = p.observe right :=
  congrArg Prod.snd (h [])

theorem equivalent_step {left right : State} (h : p.Equivalent left right) (command : Command) :
    (p.step left command).2 = (p.step right command).2 ∧
      p.Equivalent (p.step left command).1 (p.step right command).1 := by
  constructor
  · exact (List.cons.inj (congrArg Prod.fst (h [command]))).1
  · intro trace
    have same := h (command :: trace)
    have sameObservation := congrArg Prod.snd same
    exact Prod.ext (List.cons.inj (congrArg Prod.fst same)).2 sameObservation

abbrev ReducedState : Type u := Quotient p.behavior

def encode (s : State) : p.ReducedState := Quotient.mk _ s

theorem encode_eq_iff {left right : State} : p.encode left = p.encode right ↔ p.Equivalent left right :=
  ⟨@Quotient.exact State p.behavior left right, @Quotient.sound State p.behavior left right⟩

/-- Equivalent states have the same current observation and command reply.
    Their successors remain equivalent, so both operations descend to the quotient. -/
def reduced : Protocol p.ReducedState Command Reply Observation where
  step state command := Quotient.lift
    (fun s => (p.encode (p.step s command).1, (p.step s command).2))
    (fun _ _ h =>
      let same := p.equivalent_step h command
      Prod.ext (p.encode_eq_iff.mpr same.2) same.1)
    state
  observe := Quotient.lift p.observe (fun _ _ h => p.equivalent_observation h)

theorem reduced_run (s : State) (trace : List Command) :
    p.reduced.run (p.encode s) trace = p.run s trace := by
  induction trace generalizing s with
  | nil => rfl
  | cons command rest ih =>
    change ((p.step s command).2 :: (p.reduced.run (p.encode (p.step s command).1) rest).1,
        (p.reduced.run (p.encode (p.step s command).1) rest).2) =
      ((p.step s command).2 :: (p.run (p.step s command).1 rest).1,
        (p.run (p.step s command).1 rest).2)
    rw [ih]

theorem reduced_equivalent_iff_equal {left right : p.ReducedState} :
    p.reduced.Equivalent left right ↔ left = right := by
  induction left using Quotient.inductionOn with
  | _ s =>
    induction right using Quotient.inductionOn with
    | _ t =>
      constructor
      · intro same
        apply p.encode_eq_iff.mpr
        intro trace
        have sameTrace := same trace
        change p.reduced.run (p.encode s) trace = p.reduced.run (p.encode t) trace at sameTrace
        simpa only [p.reduced_run] using sameTrace
      · intro same trace
        rw [same]

/-- An exact encoding can merge only states with the same future behavior. -/
def Exact {View : Type y} (view : State → View) : Prop :=
  ∀ {left right}, view left = view right → p.Equivalent left right

theorem encode_exact : p.Exact p.encode := fun same => p.encode_eq_iff.mp same

/-- A view may have values that never represent a concrete state. Coarseness only
    requires recovering behavior on the image of the view. -/
abbrev Attained {View : Type y} (view : State → View) := {v : View // ∃ s, view s = v}

def attained {View : Type y} (view : State → View) (s : State) : Attained view :=
  ⟨view s, ⟨s, rfl⟩⟩

/-- Every exact representation determines the quotient. Conversely, determining
    the quotient suffices for exactness by preservation of every finite trace. -/
theorem exact_iff_factors {View : Type y} (view : State → View) :
    p.Exact view ↔ ∃ project : Attained view → p.ReducedState,
      ∀ s, project (attained view s) = p.encode s := by
  constructor
  · intro exactView
    refine ⟨fun v => p.encode (Classical.choose v.property), fun s => p.encode_eq_iff.mpr ?_⟩
    apply exactView
    exact Classical.choose_spec (attained view s).property
  · rintro ⟨project, recovers⟩ left right same
    apply p.encode_eq_iff.mp
    rw [← recovers left, ← recovers right]
    exact congrArg project (Subtype.ext same)

theorem factor_unique {View : Type y} {view : State → View}
    {project other : Attained view → p.ReducedState}
    (recovers : ∀ s, project (attained view s) = p.encode s)
    (otherRecovers : ∀ s, other (attained view s) = p.encode s) :
    project = other := by
  funext v
  obtain ⟨s, same⟩ := v.property
  have attainedEq : attained view s = v := Subtype.ext same
  rw [← attainedEq, recovers, otherRecovers]

end Protocol

end Rim.Foundation
