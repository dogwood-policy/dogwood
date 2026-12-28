# sell_nonzero_proceeds_decimal

In a Cedar expression, `==` and `!=` are the only operators on a decimal, and
`<`, `<=`, `>` and `>=` do not type-check there. Inside
`temporal { … }`, `<`, `<=`, `>` and `>=` order two decimals (see
[Comparisons](../../guide/04-temporal-expressions.md#comparisons)). This
policy permits `SellShares` only when the sale's `proceeds` is not zero, using
`!=`. The optional `output` attribute is guarded first with
`context has output` before its field is read.

Referenced by `guide/02-policy-language.md` — The Policy Language.
