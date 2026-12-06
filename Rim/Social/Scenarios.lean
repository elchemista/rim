import Rim.Social.Proofs

namespace Rim.Social.Scenarios

private def act (a b : Nat) (op : FriendshipAct) : Command := .connect a b (.friendship op)

/-- Two registered profiles with a unilateral follow, two posts, and a reopened request. -/
private def reopened : State := runCommands {} [
  .profile 1 "A", .profile 2 "B", .connect 1 2 .follow,
  .publish 2 .publicPost "First", .publish 2 .friendsOnly "Second",
  act 1 2 .request, act 1 2 (.withdraw 1), act 1 2 .request]

private def late := execute reopened (act 2 1 (.accept 1))
private def accepted := execute late.state (act 2 1 (.accept 2))
private def sequences (s : State) (viewer : Nat) := (s.feed viewer).map Post.sequence

theorem late_accept_then_current_accept :
    reopened.bonds (pair 1 2) = ⟨2, .pending 1 2⟩ ∧
    late.error = some .staleRequest ∧ late.state.bonds (pair 1 2) = ⟨2, .pending 1 2⟩ ∧
    sequences late.state 1 = [1] ∧ accepted.error = none ∧
    accepted.state.areFriends 1 2 = true ∧ accepted.state.areFriends 2 1 = true ∧
    sequences accepted.state 1 = [2, 1] := by decide +kernel

/-- In the same reachable state, both messages name the same sender and recipient.
    Any representation supporting exact acceptance must separate these two messages. -/
theorem reopened_requires_distinct_observations {View : Type} (observe : Nat → View)
    (correct : ∃ classify : View → Bool, ∀ g,
      classify (observe g) = (execute reopened (act 2 1 (.accept g))).error.isNone) :
    observe 1 ≠ observe 2 := by
  intro same
  have equivalent := (exact_decision_iff _ _).mp correct 1 2 same
  have different : (execute reopened (act 2 1 (.accept 1))).error.isNone ≠
      (execute reopened (act 2 1 (.accept 2))).error.isNone := by decide +kernel
  exact different equivalent

theorem pending_roles_checked :
    (execute reopened (act 1 2 (.accept 2))).error = some .wrongRequest ∧
    (execute reopened (act 2 1 (.withdraw 2))).error = some .wrongRequest ∧
    (execute reopened (act 1 2 (.decline 2))).error = some .wrongRequest ∧
    (execute reopened (act 2 1 (.decline 2))).state.bonds (pair 1 2) = ⟨2, .idle⟩ ∧
    (execute reopened (act 2 1 .request)).error = some .alreadyPending := by decide +kernel

theorem same_pair_order_matters :
    let accept := act 2 1 (.accept 2)
    let withdraw := act 1 2 (.withdraw 2)
    ((runCommands reopened [accept, withdraw]).bonds (pair 1 2)).phase = .friends ∧
      ((runCommands reopened [withdraw, accept]).bonds (pair 1 2)).phase = .idle := by
  decide +kernel

private def blocked := (execute accepted.state (.connect 2 1 .block)).state
private def unblocked := (execute blocked (.connect 2 1 .unblock)).state

theorem block_and_unblock :
    sequences blocked 1 = [] ∧ blocked.readPost? 1 1 = none ∧
    (execute blocked (act 1 2 .request)).error = some .blocked ∧
    sequences unblocked 1 = [] ∧ (unblocked.readPost? 1 1).isSome = true ∧
    unblocked.readPost? 1 2 = none ∧ unblocked.bonds (pair 1 2) = ⟨2, .idle⟩ ∧
    (execute unblocked (act 1 2 .request)).state.bonds (pair 1 2) = ⟨3, .pending 1 2⟩ := by decide +kernel

theorem separate_pairs :
    let s := runCommands reopened [.profile 3 "C", act 1 3 .request, act 3 1 (.accept 1)]
    s.bonds (pair 1 3) = ⟨1, .friends⟩ ∧ s.bonds (pair 1 2) = ⟨2, .pending 1 2⟩ := by decide +kernel

theorem invalid_commands :
    (execute reopened (.connect 1 1 .follow)).error = some .sameProfile ∧
    (execute reopened (.connect 1 99 .follow)).error = some .unknownProfile ∧
    (execute reopened (.publish 99 .publicPost "Third")).error = some .unknownProfile ∧
    (execute reopened (.profile 1 "C")).error = some .duplicateProfile ∧
    (execute reopened (.publish 1 .publicPost " ")).error = some .emptyText ∧
    (execute accepted.state (act 1 2 .unfriend)).state.areFriends 2 1 = false := by decide +kernel

end Rim.Social.Scenarios
