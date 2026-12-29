# refund_at_most_last_charge

This bundle exercises `>` between a request's `decimal` amount and a
`decimal` that an earlier tool response returned.

Forbid a `refund` of more than the last charge that the `lookup_customer`
tool returned for the customer in the same session. The tool returns
`output.last_charge: decimal`. Each tool carries the session id in
`context.system.sessionId`. Every event of the default event schema has a
`sessionId` field, and the trace logs the same id there. Thus the predicates
match only a lookup response for the same customer, in the session of the
refund.

The rule reads only the most recent lookup response with an
`output.last_charge` for the same customer in the same session. Under the
default event schema, only responses of the same agent count. The right side
of `since` matches such a response in the last 24 hours and binds its charge.
The left side, a negated response predicate, must hold at each event after
that response. Thus only the most recent such response can be the anchor of
`since`, and a later one replaces the earlier charge. If the session has no
such response for the customer in the last 24 hours, the rule forbids no
refund.

The left side has `output.last_charge: *`, so after a lookup response without
an `output.last_charge`, the earlier charge stays the limit.

```text
permit (principal, action, resource);

@id("refund_at_most_last_charge")
forbid (principal, action == Shop::Action::"refund", resource)
when temporal {
    exists (charge: decimal). (
        (!Shop::Action::"lookup_customer"::response{
            input.customerId: context.input.customerId,
            output.last_charge: *,
            sessionId: context.system.sessionId
        } since within 24h Shop::Action::"lookup_customer"::response{
            input.customerId: context.input.customerId,
            output.last_charge: charge,
            sessionId: context.system.sessionId
        })
        && context.input.amount > charge
    )
};
```

## Replay

In session `sess1`, agent `a1` calls `lookup_customer` for customer `c1` at
`@0`, and the response at `@1` returns a last charge of `42.50`. A second
lookup at `@240` gets a response at `@241` with a last charge of `100.00`. A
third lookup at `@420` gets a response at `@421` with no `output`. A response
is a history event, so it gets no verdict.

| Decision point | Request | Last charge | Verdict |
|---|---|---|---|
| `@0` | `lookup_customer` for `c1` | none yet | allow |
| `@60` | refund `50.00` to `c1` in session `sess2` | none in `sess2` | allow |
| `@120` | refund `42.500` to `c1` | `42.50` | allow |
| `@180` | refund `42.51` to `c1` | `42.50` | deny |
| `@240` | `lookup_customer` for `c1` | `42.50` | allow |
| `@300` | refund `50.00` to `c1` | `100.00` | allow |
| `@360` | refund `100.01` to `c1` | `100.00` | deny |
| `@420` | `lookup_customer` for `c1` | `100.00` | allow |
| `@480` | refund `150.00` to `c1` | `100.00` | deny |

The refund at `@60` is in session `sess2`, which has no lookup response, so
the rule does not forbid it. The refund at `@120` is equal to the charge,
because `42.500` and `42.50` are one value, so `>` does not hold. The refund
at `@300` is more than the first charge, but the response at `@241` replaced
that charge with `100.00`. The response at `@421` has no `output`, so the
charge stays `100.00`, and the rule forbids the refund at `@480`.

## Files

- `policy.dw`: the catch-all `permit` and the `forbid` with the ordering.
- `schema.cedarschema`: the `Shop` action schema, with `lookup_customer`
  (`customerId`, and `output.last_charge: decimal`) and `refund` (`customerId`,
  `amount: decimal`), each with `system.sessionId`.
- `trace.log`: three lookups and their responses in session `sess1`, and six
  refunds, one of them in session `sess2`.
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
