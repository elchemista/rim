# RIM

The Relational Interaction Model (RIM) is a Lean 4 specification for interactions that create, change, and end relationships. It gives each relationship a key and distinguishes successive episodes at that key. Commands can then refer to the specific episode they intend to change.

Consider a request that is withdrawn and issued again between the same participants. An acceptance for the first request can arrive while the second is pending. The protocol has to reject the old acceptance and preserve the new request.

## Run the example

Use Elan to select the Lean toolchain pinned in `lean-toolchain`. Run these commands from the repository root.

```sh
lake build
lake exe social --demo
```

In the demo, the first acceptance is rejected, the second request remains pending, and accepting it changes which posts the requester can read.

```text
> accept 2 1 1
rejected | stale request generation
> status 1 2
following=true | friendship=pending #2 (1 -> 2)
> accept 2 1 2
ok
```

Run `lake exe social` for an interactive session, or use `lake exe social --help` to see the commands. The example uses simulated users and one ordered stream of commands. Each run starts with empty in-memory state.

## What Lean verifies

| Result | Scope |
| --- | --- |
| Consistency, independence, and minimality | A finite protocol satisfies all four laws for confirmable episodes. For each law, a countermodel satisfies the other three and violates that law. Therefore no proper subset entails the full specification. [Foundation](Rim/Foundation.lean) |
| Episode identity and replay | A retired episode stays absent through every finite continuation. A correct confirmation decision requires enough information to distinguish episodes that can each be pending at the same key. [Protocol laws](Rim/Foundation/Laws.lean) |
| Minimal behavioral representation | For fixed commands, replies, and observations, the quotient identifies exactly those states with the same behavior on every finite command trace. Every exact representation determines this quotient. [Observation](Rim/Foundation/Observation.lean) |
| Executable behavior | Lean checks the friendship lifecycle, stale requests, the effects of blocks, and current feed visibility and ordering. The terminal program calls the same transition function used by these proofs. [Proofs](Rim/Social/Proofs.lean) · [Scenarios](Rim/Social/Scenarios.lean) |

The four laws concern deterministic protocols with proposal, confirmation, and closure. They apply at the protocol boundary, where the application supplies the caller context and validates any external authority. The implementation in this repository is a Lean specification and terminal example. An application runtime supplies authentication, storage, and transaction boundaries.

[Technical documentation](docs/protocol-model.md) · [Research manifesto](MANIFESTO.md) · [MIT license](LICENSE)
