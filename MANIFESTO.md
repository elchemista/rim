# RIM research manifesto

A relationship has a history. The same people or resources can enter, leave, and re-enter a relationship under the same terms. An interaction that refers to an earlier episode can arrive during a later one. A protocol should say which episode the interaction addresses and what effect it has.

## Make the lifecycle explicit

A relationship key identifies the context in which a relationship can exist. An episode identifies a particular occurrence at that key. A protocol defines the acts that propose an episode, bring it into effect, and close it. Pending and active states carry different consequences. Applications should be able to query those differences and use them when deciding what to do next.

Authority and relational effect need separate rules. An application establishes who may submit a command. The protocol determines what that command does to the episode it addresses. This lets the application change its permission policy while keeping the meaning of the underlying transition explicit.

## State what can compose

Interactions can run in either order when their effects are independent. Distinct relationship keys provide an effective boundary where all relevant state and constraints are local to those keys. If two interactions depend on shared availability or a common limit, the protocol must account for that dependency. Any claim of commutation should say which observations agree after the two orders of execution.

## Prove the laws within a declared model

RIM currently studies deterministic protocols with confirmable episodes. It makes four requirements precise. Individuation identifies which confirmation succeeds. Constitution defines what makes an episode active. Continuity prevents a retired episode from returning under the same identity. Composition specifies equality of final state for commands on distinct keys in the class of protocols that satisfies that law.

Lean verifies a model that satisfies all four requirements and a countermodel for each requirement in isolation. Together they establish independence and minimality under removal for this set of laws. Broader claims about relational protocols require their own state space, command semantics, and observations. [Formal laws](Rim/Foundation/Laws.lean) · [Independence and minimality](Rim/Foundation.lean)

## Keep the distinctions that affect behavior

Two states can look identical now and give different answers to the next command. The behavioral quotient gives a precise criterion for merging states. They can share a representation exactly when every finite continuation gives the same replies and final observation. This makes information minimality a property of the chosen interface and makes it possible to test whether a proposed representation has lost a necessary distinction. [Behavioral observation](Rim/Foundation/Observation.lean)

[Read the technical documentation](docs/protocol-model.md)
