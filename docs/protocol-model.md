# Protocol model

RIM specifies how an interaction addresses a relationship episode, determines whether a command is admissible, and changes the observable state. Lean checks the laws for a class of deterministic episode protocols and executes a small friendship protocol as a worked example.

## Core semantics

An `EpisodeProtocol State Key Episode` supplies two functions. The phase function maps a state and a relationship key to `idle`, `pending e`, or `active e`. The step function maps a state and a command to an optional successor state. Every command carries a key and an episode. The command forms are `propose`, `confirm`, and `close`.

A key addresses a relationship slot. An episode identifies an occurrence within that slot. For example, two successive requests between the same participants have the same key and different episode identifiers. At any given state the phase at a key exposes at most one episode. An implementation can store additional information in its state type, including a record of retired episodes.

A step returning `none` rejects the command. The `execute` function returns the input state on rejection, and `run` folds `execute` over a finite list of commands. The laws quantify over states in the protocol's declared state type. A confirmation reaches the abstract step after caller and transport checks. The protocol determines admissibility at this boundary. [Core definitions](../Rim/Foundation/Laws.lean)

## Four laws

| Law | What the predicate requires |
| --- | --- |
| Individuation | A confirmation of episode `e` at key `k` succeeds exactly when the phase at `k` is `pending e`. |
| Constitution | A successful confirmation makes its episode active at its key. A transition that newly makes an episode active must be its confirmation. |
| Continuity | If a transition removes episode `e` from the phase at key `k`, every finite continuation leaves `e` absent at `k`. A transition from pending to active keeps the same episode in the phase. |
| Composition | Executing two commands with different keys yields the same resulting state in either order. The equality concerns resulting states. |

`retired_confirmation_rejected` derives replay rejection from Individuation and Continuity. Once an episode leaves its key, every later confirmation of that episode is rejected and leaves the input state unchanged.

`confirmation_encoding_injective` fixes a key and assumes that every episode can occur in a pending state there. If a function of the state and the encoded episode can decide confirmation exactly, the episode encoding must be injective at that key. The proof uses a state that accepts one of two episodes and rejects the other. [Law predicates and derived theorems](../Rim/Foundation/Laws.lean)

### Independence and minimality

The finite model has two keys and two possible episodes at each key. Lean checks all four laws for its regular variant. The lifecycle proof proposes and confirms an episode, closes it, proposes a new one, rejects the retired confirmation, and accepts the current confirmation.

| Countermodel | Reachable failure |
| --- | --- |
| Unrequested confirmation | A fresh key accepts confirmation without a pending episode. |
| Premature activation | A proposal makes an episode active. |
| Reused episode | A new proposal reintroduces an episode that has left the key. |
| Cross-key guard | A proposal on one key depends on whether the other key is idle, so reversing two proposals changes the final state. |

Lean proves that each variant satisfies the other three laws over its declared state space. `entails_iff_included` characterizes entailment among these four predicates. A set of them entails a given law exactly when the set contains it. `proper_subset_insufficient` gives a finite countermodel for each proper subset. This is minimality under removal from the four-law basis. [Finite model and witnesses](../Rim/Foundation/Countermodels.lean) · [Entailment theorems](../Rim/Foundation.lean)

## Exact behavioral observations

The behavioral interface fixes the types of states, commands, replies, and observations. Its step returns a successor state and a reply, and its observation function reads the state. Running a finite command trace returns the replies in order and the final observation. The empty trace returns the current observation.

Two states are behaviorally equivalent when they return the same result for every finite trace. Lean constructs the quotient of states by this equivalence. The reduced protocol preserves every trace result and identifies exactly the equivalent states. An encoding is exact when equality of its values implies behavioral equivalence. Every exact encoding projects uniquely to the quotient on the values it attains. The quotient is therefore the coarsest exact representation for the specified commands, replies, and observations. [Behavioral quotient](../Rim/Foundation/Observation.lean)

## Executable friendship example

The example uses a symmetric key for friendship and a directed key for follow. A request records the sender, recipient, and a generation local to the friendship key. Acceptance checks both the recipient and the pending generation. Withdrawing the first request and opening another advances the generation. A delayed acceptance of the first request leaves the second pending. The prototype retains the generation across blocking and unblocking within a run. [Transitions](../Rim/Social.lean) · [Friendship proofs](../Rim/Social/Proofs.lean)

Both pending states can produce identical current feeds for all viewers, even though accepting the first request succeeds in one state and is rejected as stale in the other. Lean proves that the two states have distinct behavioral classes when the interface observes feeds and records each command's error or success. [Observation example](../Rim/Social/Observation.lean)

## Runtime integration

The repository ships an in-memory Lean executable that runs a single ordered command stream. The terminal provides participant IDs as inputs. Production integration would supply authenticated identities, durable storage, and the ordering or atomicity needed to preserve the specified transitions. In particular, restoring state must retain the information that prevents a retired episode from being mistaken for a pending one.

An Elixir implementation can use the Lean transitions as a reference for conformance. Its command boundary would translate identities, keys, and episode identifiers into protocol inputs. Its storage and concurrency model would define how each committed operation corresponds to a model step. A conformance check compares mapped states, replies, and observations after commands and traces. Workflows with shared constraints across keys need an explicit coordination rule. Composition applies where the final state is independent of the order of the two commands. [Executable entry point](../Main.lean) · [Verified scenarios](../Rim/Social/Scenarios.lean)
