# What Dogwood 1.2's formal semantics proves about your policies

> A policy should mean the same thing wherever it runs: the same request, the same history, the same answer.
>
> With three engines and a growing language, that is harder to guarantee than it sounds.

[Dogwood](https://aws.amazon.com/blogs/opensource/introducing-dogwood-runtime-verification-for-ai-agents/) is an open source governance language for LLM agents and their tools. A Dogwood policy decides whether an agent may perform an action based on what happened before, for example "every user may call `Read`, but no more than three times an hour each." Three different engines evaluate Dogwood policies today: the reference engine in the [Dogwood repository](https://github.com/dogwood-policy/dogwood), the [Dogwood local engine](https://github.com/dogwood-policy/dogwood-local-engine), and the engine behind [Amazon Bedrock AgentCore temporal policies](https://aws.amazon.com/blogs/machine-learning/control-agent-behaviors-and-cost-beyond-a-single-action-new-capabilities-in-amazon-bedrock-agentcore/). The different engines are written in different programming languages and optimized for different workloads, but they must agree on every decision. If they disagree, the same policy may allow an agent's action in one deployment and deny it in another.

When you write a policy, you should not have to know which engine will run it. That only works if Dogwood has one definition that leaves no room for ambiguity, and every engine follows it. We designed Dogwood with that goal from the beginning, on logics that have been studied for decades. But each new version makes the language more expressive, so that you can write policies for more use cases, and each new construct adds edge cases. Keeping every engine consistent by hand only gets harder.

With Dogwood 1.2 we released a formal semantics of Dogwood, a mathematical definition of what every Dogwood construct means. We wrote it in [Lean](https://lean-lang.org), a language for writing programs and mathematically proving properties about them. Lean checks every step of every proof. The semantics also includes an evaluator, a program that computes Dogwood's decisions, and a proof shows that its decisions are the semantics' for every policy that Dogwood's checker (`dogwood validate`) accepts.

## What the semantics settles and proves

The semantics gives a meaning to every policy, including policies that Dogwood's checker rejects. Writing it forced decisions on cases that the engines had handled without a stated rule. Take the policy from the start of this post, which lets each user call `Read` three times an hour, and a user, Alice, who has not called it yet this hour. In Dogwood 1.1, an event with no user attached could still name Alice as its caller, and the reference engine counted it against her limit. Three such events were enough to deny her first real call. Someone else had spent Alice's quota. The Lean semantics surfaced this case, and Dogwood 1.2 refuses an event that names a caller it did not come from.

The Lean semantics also lets us prove properties for every policy and every input, where tests can only sample them. For example, we prove the following theorems for Dogwood:

- **Bad data can't let an action through.** A policy that passes Dogwood's checker never allows an action because a value it reads from past events is missing or has the wrong type.
- **One user's history never counts against another.** By default, a policy that looks at past calls sees only the calls of the user making the request, and never events that falsely claim to come from that user.
- **The past is settled.** A decision never changes because of something that happens later.
- **Old events are safe to forget.** An engine can forget events that are too old for any policy to look at without changing any decision, as long as timestamps never go backwards and the policies stay the same.

We check an engine against the semantics by running it and the evaluator on the same tests and comparing decisions at every event. The semantics, its proofs and the tests are in `dogwood-lean/` in the [Dogwood repository](https://github.com/dogwood-policy/dogwood), for you to read, run and extend. Our next step is an engine that is proved, not only tested, to decide as the semantics does.
