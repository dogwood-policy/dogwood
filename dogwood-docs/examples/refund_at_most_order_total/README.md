# refund_at_most_order_total

This bundle exercises `>` between two `decimal`s, a refund amount and an
order total.

Forbid a `Refund` of more than the total of its order, when the same agent
placed the order. The rule finds an `Order` request of the same agent with the
same `orderId` in the last 24 hours, and binds its total. Then it compares the
refund amount with that total by value, as Cedar's `lessThan` compares
decimals.

```text
permit (principal, action, resource);

@id("refund_at_most_order_total")
forbid (principal, action == Shop::Action::"Refund", resource)
when temporal {
    exists (total: decimal). (
        formerly within 24h Shop::Action::"Order"::request{ input.orderId: context.input.orderId, input.total: total }
        && context.input.amount > total
    )
};
```

## Replay

| Decision point | Request | Order total | Verdict |
|---|---|---|---|
| `@0` | order `o1` | `50.00` | allow |
| `@60` | refund `50.000` for `o1` | `50.00` | allow |
| `@120` | refund `50.0001` for `o1` | `50.00` | deny |
| `@180` | order `o2` | `10.25` | allow |
| `@240` | refund `9.5` for `o2` | `10.25` | allow |
| `@300` | refund `10.3` for `o2` | `10.25` | deny |
| `@360` | refund `20.5` for `o1` | `50.00` | allow |

The refund at `@60` is equal to the total, because `50.000` and `50.00` are
one value, so `>` does not hold. The refund at `@120` is larger by `0.0001`,
the smallest step of a Cedar `decimal`. At `@240`, `9.5` is less than `10.25`
by value, although the text `"9.5"` sorts after the text `"10.25"`. The
refund at `@360` is more than the total of `o2`, but less than the total of
`o1`, its order.

The `forbid` applies only when an `Order` request of the same agent with that
`orderId` occurred in the last 24 hours. Under the default event schema, only
past events of the request's principal count. Thus the `permit` allows a
refund for an order that another agent placed. It also allows a refund for an
order that no `Order` request in the last 24 hours shows.

## Files

- `policy.dw`: the catch-all `permit` and the `forbid` with the ordering.
- `schema.cedarschema`: the `Shop` action schema, with `Order` (`orderId`,
  `total: decimal`) and `Refund` (`orderId`, `amount: decimal`).
- `trace.log`: two orders by agent `a1`, each followed by refunds, and a last
  refund for the first order.
- `expected.out`: the per-decision-point verdict stream.
- `explain.out`: the `dogwood explain` output.

Reproduce (run from this directory):

```
dogwood validate policy.dw --policy-schema schema.cedarschema
dogwood replay   policy.dw --policy-schema schema.cedarschema --trace trace.log
dogwood explain  policy.dw --policy-schema schema.cedarschema
```

World: `shop`. Default event schema; no providers.

Referenced by guide/04-temporal-expressions.md (comparisons).
