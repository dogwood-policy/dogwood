# sell_small_proceeds_decimal_method

Decimal `.lessThan(...)` method call, which is how a Cedar expression orders
decimals. In a Cedar expression, `<`, `<=`, `>` and `>=` do not type-check on
`decimal`, so use the decimal comparison methods (`lessThan`,
`lessThanOrEqual`, `greaterThan`, `greaterThanOrEqual`). Inside
`temporal { … }`, `<`, `<=`, `>` and `>=` order two decimals (see
[Comparisons](../../guide/04-temporal-expressions.md#comparisons)).

Here the policy permits `SellShares` only when the (optional) output's
`proceeds` is below `decimal("0.5")`. Because `output` is an optional context
attribute, the condition guards it with `context has output` before projecting
`context.output.proceeds`.

Adapted to `SellSharesOutput.proceeds` (a `decimal`) because the Drupe
schema has no `severityScore` action field to compare against.

Referenced by `guide/02-policy-language.md` — The Policy Language.
