# 0106 — Reading `context.output` and decimal equality

Every `when` clause we've written so far looked at
`context.input` — the arguments the tool was invoked with. Tool
schemas also declare an *output* shape, and a policy can read it
through `context.output`. This case introduces two facts about
that read.

```
permit (
    principal,
    action == Drupe::Action::"SellShares",
    resource
)
when {
    if context has output
    then context.output.proceeds == decimal("0.0")
    else false
};
```

## `output` is optional

In the shared schema the request context is
`{ system, input, output? }` — the `?` means `output` is only
present after the tool has resolved. A clause that mentions
`context.output.X` is therefore implicitly a *post-output* check:
it only makes sense once the result is in hand. Guard the read
with `context has output` (or an `if context has output then …
else …` like above) so the clause is well-typed for both
pre-response and post-response evaluation.

## In a Cedar expression, `==` and `!=` are the only operators on decimals

The `SellShares` action declares `proceeds` as a `decimal`.
In a Cedar expression, `==` and `!=` are valid on decimals,
while `<`, `<=`, `>`, `>=` fail type-checking. To order two
decimals there, use the decimal methods, such as `.lessThan(…)`.
Inside `temporal { … }`, `<`, `<=`, `>` and `>=` order two
decimals (see the Comparisons section of guide chapter 4).
Section 3 returns to `context.output` with examples that read
non-decimal output fields and that compose output reads with
temporal history.
