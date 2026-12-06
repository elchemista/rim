import Rim.Foundation.Observation
import Rim.Social.Proofs

namespace Rim.Social

/-- This interface exposes the feed of each viewer and the success or rejection of
    every command. A command uses the same transition as the terminal interface. -/
def feedProtocol : Foundation.Protocol State Command (Option Reason) (UserId → List Post) where
  step s cmd :=
    let reply := execute s cmd
    (reply.state, reply.error)
  observe := State.feed

private def firstRequest : State := runCommands {} [
  .profile 1 "A", .profile 2 "B", .connect 1 2 .follow,
  .publish 2 .publicPost "First", .publish 2 .friendsOnly "Second",
  .connect 1 2 (.friendship .request)]

private def secondRequest : State := runCommands firstRequest [
  .connect 1 2 (.friendship (.withdraw 1)), .connect 1 2 (.friendship .request)]

private def acceptFirst : Command := .connect 2 1 (.friendship (.accept 1))

private theorem sameFriends (a b : UserId) :
    firstRequest.areFriends a b = secondRequest.areFriends a b := by
  change ((put (fun _ => ({} : Slot)) (pair 1 2) ⟨1, .pending 1 2⟩ (pair a b)).phase ==
      .friends) =
    ((put (put (put (fun _ => ({} : Slot)) (pair 1 2) ⟨1, .pending 1 2⟩) (pair 1 2)
      ⟨1, .idle⟩) (pair 1 2) ⟨2, .pending 1 2⟩ (pair a b)).phase == .friends)
  by_cases same : pair a b = pair 1 2 <;> simp [put, same]

private theorem sameFeeds : feedProtocol.observe firstRequest = feedProtocol.observe secondRequest := by
  funext viewer
  change firstRequest.feed viewer = secondRequest.feed viewer
  unfold State.feed
  have samePosts : firstRequest.timeline.posts = secondRequest.timeline.posts := rfl
  rw [samePosts]
  congr 1
  funext post
  have sameProfiles : firstRequest.profiles viewer = secondRequest.profiles viewer := rfl
  have sameBlocks : firstRequest.blockedBetween viewer post.author =
      secondRequest.blockedBetween viewer post.author := rfl
  have sameFollows : firstRequest.following (viewer, post.author) =
      secondRequest.following (viewer, post.author) := rfl
  simp only [State.inFeed, State.canRead, sameProfiles, sameBlocks, sameFollows, sameFriends]

private theorem confirmationReplies :
    (feedProtocol.step firstRequest acceptFirst).2 = none ∧
      (feedProtocol.step secondRequest acceptFirst).2 = some .staleRequest := by decide +kernel

/-- An exact protocol representation must distinguish these two reachable states.
    All feeds agree now, while accepting the first request distinguishes them. -/
theorem same_feed_distinct_reduced_states :
    ∃ left right : State, feedProtocol.observe left = feedProtocol.observe right ∧
      feedProtocol.encode left ≠ feedProtocol.encode right := by
  refine ⟨firstRequest, secondRequest, sameFeeds, fun same => ?_⟩
  have sameReply := (feedProtocol.equivalent_step (feedProtocol.encode_eq_iff.mp same) acceptFirst).1
  rw [confirmationReplies.1, confirmationReplies.2] at sameReply
  contradiction

theorem current_feeds_not_exact : ¬ feedProtocol.Exact feedProtocol.observe := by
  intro exactFeeds
  obtain ⟨_, _, same, distinct⟩ := same_feed_distinct_reduced_states
  exact distinct (feedProtocol.encode_eq_iff.mpr (exactFeeds same))

end Rim.Social
