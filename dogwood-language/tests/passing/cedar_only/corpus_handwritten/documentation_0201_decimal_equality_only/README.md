# 0201 — Decimals take only the operators `==` and `!=` in a Cedar expression

Dogwood borrows Cedar's decimal type for fields like
`SellShares.proceeds` (see 0006 for an earlier proceeds-style
example). In a Cedar expression, decimals are restricted: you
can ask *equal* or *not equal* with `==` and `!=`, and you order
them with the decimal methods (`.lessThan(…)`), not with `<`.

```
permit (
    principal,
    action == Drupe::Action::"SellShares",
    resource
)
when {
    context has output && context.output.proceeds != decimal("0.0")
};
```

## The new idea

- A `decimal("...")` literal is the only way to write a decimal
  constant. The string form pins the precision exactly.
- In a Cedar expression, the validator only accepts `==` and
  `!=` on decimal operands. Writing
  `context.output.proceeds < decimal("100.0")` there fails
  type-checking.
- `output` is optional in the tool-action context, so reads of
  `context.output.X` should be guarded with `context has output`
  (or `if context has output then ... else ...`). The guard is
  what makes the access well-typed when the tool hasn't resolved
  yet.

## Patterns when you actually need a threshold

To order a money-like `decimal` in a Cedar expression, use the
decimal methods. For example, behind the `context has output`
guard, `context.output.proceeds.lessThan(decimal("100.0"))`
holds when the proceeds are less than 100. Inside
`temporal { … }`, `<`, `<=`, `>` and `>=` order two decimals
(see the Comparisons section of guide chapter 4). Write each
literal bound as a decimal literal, such as `decimal("100.0")`.
A `Long` does not order against a `decimal` in a Cedar
expression or inside `temporal { … }`.
