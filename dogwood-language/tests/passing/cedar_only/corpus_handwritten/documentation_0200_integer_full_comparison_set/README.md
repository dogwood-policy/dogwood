# 0200 - The full set of integer comparison operators

`context.input.shares` on `SellShares` is declared `Long`, so the
full suite of ordered comparisons is available on it. This case
spreads those operators across two contrasting rules.

## The six operators

`Long` (and any other integer field) supports:

| Operator | Meaning                  |
|----------|--------------------------|
| `==`     | equal                    |
| `!=`     | not equal                |
| `<`      | strictly less than       |
| `<=`     | less than or equal       |
| `>`      | strictly greater than    |
| `>=`     | greater than or equal    |

`policy_1.dw` permits `SellShares` only when `shares` is in the
closed range `[1, 1000]` and is not exactly `777` - exercising
`>=`, `<=`, and `!=` on a single field. `policy_2.dw` adds a
`forbid` rule using `>` to block trades larger than `10000`. By
deny-overrides (see 0003), the forbid wins on any overlap, so the
effective permit shape is "in [1, 1000] and not 777".

## Contrast with `decimal`

In a Cedar expression, `==` and `!=` are the only operators on a
decimal field, for example `context.output.proceeds` on
`SellShares`. Writing `context.output.proceeds < decimal("100.0")`
there fails type-checking. To order a decimal there, use the
decimal methods, such as
`context.output.proceeds.lessThan(decimal("100.0"))`. Inside
`temporal { … }`, `<`, `<=`, `>` and `>=` order two decimals.
