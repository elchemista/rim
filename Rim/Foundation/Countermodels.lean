import Rim.Foundation.Laws

namespace Rim.Foundation.Countermodels

inductive Variant where
  | regular
  | unrequestedConfirmation
  | prematureActivation
  | reusedEpisode
  | crossKeyGuard
  deriving DecidableEq, Repr

inductive Cell where
  | fresh
  | firstPending
  | firstActive
  | firstRetired
  | secondPending
  | secondActive
  | secondRetired
  deriving DecidableEq, Repr

abbrev State := Bool → Cell

def Cell.phase : Cell → Phase Bool
  | .fresh | .firstRetired | .secondRetired => .idle
  | .firstPending => .pending false
  | .firstActive => .active false
  | .secondPending => .pending true
  | .secondActive => .active true

/-- The first episode can never return once the slot has moved on to the second. -/
def Cell.retired (c : Cell) (episode : Bool) : Bool :=
  match c with
  | .firstRetired | .secondPending | .secondActive => !episode
  | .secondRetired => true
  | _ => false

private inductive Act where
  | propose | confirm | close
  deriving DecidableEq

private def action : Command Bool Bool → Act
  | .propose .. => .propose
  | .confirm .. => .confirm
  | .close .. => .close

private def target : Command Bool Bool → Bool
  | .propose _ e | .confirm _ e | .close _ e => e

private def localStep (variant : Variant) (c : Cell) : Act → Bool → Option Cell
  | .propose, false =>
    if c = .fresh ∨ (variant = .reusedEpisode ∧ c = .firstRetired) then
      some (if variant = .prematureActivation then .firstActive else .firstPending)
    else none
  | .propose, true => if c = .firstRetired then some .secondPending else none
  | .confirm, false =>
    if c = .firstPending ∨ (variant = .unrequestedConfirmation ∧ c = .fresh) then
      some .firstActive
    else none
  | .confirm, true => if c = .secondPending then some .secondActive else none
  | .close, false => if c = .firstPending ∨ c = .firstActive then some .firstRetired else none
  | .close, true => if c = .secondPending ∨ c = .secondActive then some .secondRetired else none

private def guarded (variant : Variant) (s : State) (cmd : Command Bool Bool) : Bool :=
  match cmd with
  | .propose true _ => variant == .crossKeyGuard && (s false).phase != .idle
  | _ => false

private def update (s : State) (key : Bool) (next : Cell) : State :=
  fun i => if i = key then next else s i

def protocol (variant : Variant) : EpisodeProtocol State Bool Bool where
  phase s k := (s k).phase
  step s cmd :=
    if guarded variant s cmd then none
    else (localStep variant (s cmd.key) (action cmd) (target cmd)).map (update s cmd.key)

def empty : State := fun _ => .fresh

private theorem decide_individuation (v : Variant) (sound : v ≠ .unrequestedConfirmation)
    (c : Cell) (e : Bool) :
    (localStep v c .confirm e).isSome = true ↔ c.phase = .pending e := by
  cases v <;> cases c <;> cases e <;> simp_all [localStep, Cell.phase]

theorem individuation (v : Variant) (sound : v ≠ .unrequestedConfirmation) :
    Individuation (protocol v) := by
  intro s k e
  have local_decision := decide_individuation v sound (s k) e
  cases choice : localStep v (s k) .confirm e <;>
    simp_all [protocol, guarded, Command.key, action, target]

private theorem confirm_active (v : Variant) (c : Cell) (e : Bool) (next : Cell)
    (ok : localStep v c .confirm e = some next) :
    next.phase = .active e := by
  cases v <;> cases c <;> cases e <;> simp [localStep] at ok <;> subst next <;> rfl

private theorem activation_origin (v : Variant) (sound : v ≠ .prematureActivation)
    (c : Cell) (a : Act) (mentioned e : Bool) (next : Cell)
    (ok : localStep v c a mentioned = some next)
    (changed : c.phase ≠ .active e) (activated : next.phase = .active e) :
    a = .confirm ∧ mentioned = e := by
  cases v <;> cases c <;> cases a <;> cases mentioned <;> cases e <;>
    simp [localStep] at ok <;> subst next <;> simp_all [Cell.phase]

private theorem step_changes_only_key (v : Variant) (s next : State) (cmd : Command Bool Bool)
    (ok : (protocol v).step s cmd = some next) :
    ∃ c, localStep v (s cmd.key) (action cmd) (target cmd) = some c ∧
      next = update s cmd.key c := by
  simp only [protocol] at ok
  split at ok
  · contradiction
  · cases h : localStep v (s cmd.key) (action cmd) (target cmd) with
    | none => simp [h] at ok
    | some c =>
      simp [h] at ok
      exact ⟨c, rfl, ok.symm⟩

theorem constitution (v : Variant) (sound : v ≠ .prematureActivation) :
    Constitution (protocol v) := by
  constructor
  · intro s k e next ok
    obtain ⟨c, local_ok, rfl⟩ := step_changes_only_key v s next (.confirm k e) ok
    simp [protocol, Command.key, update]
    exact confirm_active v (s k) e c local_ok
  · intro s cmd k e next ok changed activated
    obtain ⟨c, local_ok, rfl⟩ := step_changes_only_key v s next cmd ok
    by_cases key_eq : k = cmd.key
    · subst k
      simp [protocol, update] at activated
      obtain ⟨confirmed, rfl⟩ :=
        activation_origin v sound (s cmd.key) (action cmd) (target cmd) e c local_ok changed activated
      cases cmd <;> simp_all [action, target, Command.key]
    · simp [protocol, update, key_eq] at changed activated
      exact (changed activated).elim

private theorem retirement_permanent (v : Variant) (sound : v ≠ .reusedEpisode)
    (c : Cell) (a : Act) (mentioned e : Bool) (next : Cell)
    (ok : localStep v c a mentioned = some next) (old : c.retired e = true) :
    next.retired e = true := by
  cases v <;> cases c <;> cases a <;> cases mentioned <;> cases e <;>
    simp [localStep] at ok <;> subst next <;> simp_all [Cell.retired]

private theorem retirement_recorded (v : Variant) (c : Cell) (a : Act)
    (mentioned e : Bool) (next : Cell) (ok : localStep v c a mentioned = some next)
    (was : c.phase.episode = some e) (left : next.phase.episode ≠ some e) :
    next.retired e = true := by
  cases v <;> cases c <;> cases a <;> cases mentioned <;> cases e <;>
    simp [localStep] at ok <;> subst next <;> simp_all [Cell.phase, Phase.episode, Cell.retired]

theorem continuity (v : Variant) (sound : v ≠ .reusedEpisode) : Continuity (protocol v) := by
  apply continuity_of_retirement (protocol v) (fun s k e => (s k).retired e = true)
  · intro s cmd k e old
    cases h : (protocol v).step s cmd with
    | none => simpa [EpisodeProtocol.execute, h] using old
    | some next =>
      obtain ⟨c, local_ok, rfl⟩ := step_changes_only_key v s next cmd h
      by_cases key_eq : k = cmd.key
      · subst k
        simpa [EpisodeProtocol.execute, h, update] using
          retirement_permanent v sound _ _ _ e c local_ok old
      · simpa [EpisodeProtocol.execute, h, update, key_eq] using old
  · intro s k e old
    cases eq : s k <;> cases e <;> simp_all [protocol, Cell.phase, Phase.episode, Cell.retired]
  · intro s cmd k e was left
    cases h : (protocol v).step s cmd with
    | none => exact (left (by simpa [EpisodeProtocol.execute, h] using was)).elim
    | some next =>
      obtain ⟨c, local_ok, rfl⟩ := step_changes_only_key v s next cmd h
      simp only [EpisodeProtocol.execute, h, Option.getD_some] at left
      by_cases key_eq : k = cmd.key
      · subst k
        have left_local : c.phase.episode ≠ some e := by
          simpa [protocol, update] using left
        simp [EpisodeProtocol.execute, h, update]
        exact retirement_recorded v _ _ _ e c local_ok was left_local
      · exact (left (by simpa [protocol, update, key_eq] using was)).elim

private theorem execute_local (v : Variant) (sound : v ≠ .crossKeyGuard)
    (s : State) (cmd : Command Bool Bool) :
    (protocol v).execute s cmd =
      update s cmd.key ((localStep v (s cmd.key) (action cmd) (target cmd)).getD (s cmd.key)) := by
  have unguarded : guarded v s cmd = false := by
    cases v <;> cases cmd <;> simp_all [guarded] <;> split <;> simp
  cases h : localStep v (s cmd.key) (action cmd) (target cmd)
  · simp [EpisodeProtocol.execute, protocol, unguarded, h]
    funext k
    by_cases key_eq : k = cmd.key <;> simp [update, key_eq]
  · simp [EpisodeProtocol.execute, protocol, unguarded, h]

theorem composition (v : Variant) (sound : v ≠ .crossKeyGuard) :
    Composition (protocol v) := by
  intro s x y distinct
  simp only [execute_local v sound]
  have reverse := Ne.symm distinct
  funext k
  by_cases left : k = x.key <;> by_cases right : k = y.key <;>
    simp_all [update]

theorem regular_individuation : Individuation (protocol .regular) :=
  individuation .regular (by decide)

theorem regular_constitution : Constitution (protocol .regular) :=
  constitution .regular (by decide)

theorem regular_continuity : Continuity (protocol .regular) :=
  continuity .regular (by decide)

theorem regular_composition : Composition (protocol .regular) :=
  composition .regular (by decide)

theorem regular_lifecycle :
    let p := protocol .regular
    let proposed := p.execute empty (.propose false false)
    let active := p.execute proposed (.confirm false false)
    let closed := p.execute active (.close false false)
    let reopened := p.execute closed (.propose false true)
    p.phase proposed false = .pending false ∧ p.phase active false = .active false ∧
    p.phase closed false = .idle ∧ p.phase reopened false = .pending true ∧
    (p.step reopened (.confirm false false)).isSome = false ∧
    p.phase (p.execute reopened (.confirm false true)) false = .active true := by
  decide +kernel

theorem individuation_witness :
    ¬ Individuation (protocol .unrequestedConfirmation) ∧
      Constitution (protocol .unrequestedConfirmation) ∧
      Continuity (protocol .unrequestedConfirmation) ∧
      Composition (protocol .unrequestedConfirmation) := by
  refine ⟨?_, constitution _ (by decide), continuity _ (by decide), composition _ (by decide)⟩
  intro law
  have enabled :
      ∃ s, (protocol .unrequestedConfirmation).step empty (.confirm false false) = some s :=
    ⟨update empty false .firstActive, rfl⟩
  have pending := (law empty false false).mp enabled
  cases pending

theorem constitution_witness :
    Individuation (protocol .prematureActivation) ∧
      ¬ Constitution (protocol .prematureActivation) ∧
      Continuity (protocol .prematureActivation) ∧
      Composition (protocol .prematureActivation) := by
  refine ⟨individuation _ (by decide), ?_, continuity _ (by decide), composition _ (by decide)⟩
  intro law
  let c : Command Bool Bool := .propose false false
  let s := update empty false .firstActive
  have ok : (protocol .prematureActivation).step empty c = some s := rfl
  have changed : (protocol .prematureActivation).phase empty false ≠ .active false := by
    decide +kernel
  have activated : (protocol .prematureActivation).phase s false = .active false := rfl
  have different : c ≠ .confirm false false := by decide +kernel
  exact different (law.2 empty c false false s ok changed activated)

theorem continuity_witness :
    Individuation (protocol .reusedEpisode) ∧
      Constitution (protocol .reusedEpisode) ∧
      ¬ Continuity (protocol .reusedEpisode) ∧
      Composition (protocol .reusedEpisode) := by
  refine ⟨individuation _ (by decide), constitution _ (by decide), ?_, composition _ (by decide)⟩
  intro law
  let p := protocol .reusedEpisode
  let proposed := p.execute empty (.propose false false)
  let close : Command Bool Bool := .close false false
  have was : (p.phase proposed false).episode = some false := rfl
  have left : (p.phase (p.execute proposed close) false).episode ≠ some false := by
    decide +kernel
  exact law proposed close false false was left [.propose false false] rfl

theorem composition_witness :
    Individuation (protocol .crossKeyGuard) ∧
      Constitution (protocol .crossKeyGuard) ∧
      Continuity (protocol .crossKeyGuard) ∧
      ¬ Composition (protocol .crossKeyGuard) := by
  refine ⟨individuation _ (by decide), constitution _ (by decide), continuity _ (by decide), ?_⟩
  intro law
  let p := protocol .crossKeyGuard
  let x : Command Bool Bool := .propose false false
  let y : Command Bool Bool := .propose true false
  have different : p.phase (p.execute (p.execute empty x) y) true ≠
      p.phase (p.execute (p.execute empty y) x) true := by decide +kernel
  exact different (congrArg (fun s => p.phase s true) (law empty x y (by decide +kernel)))

end Rim.Foundation.Countermodels
