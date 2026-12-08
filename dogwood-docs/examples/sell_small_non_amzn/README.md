# sell_small_non_amzn

A core (single-request) rule mixing `when` and `unless`: permit selling under
100 shares (`context.input.shares < 100`) of any stock except AMZN
(`unless { context.input.stock == "AMZN" }`).

Referenced by `.claude/skills/autoformalize-policies/SKILL.md` — Step 2a.

`trace.log` replays one request per branch (`expected.out`):

| @ | Sale | Verdict | Why |
|---|---|---|---|
| 0 | 50 MSFT | ALLOW | `when` holds, `unless` does not |
| 100 | 50 AMZN | DENY | `unless` blocks it |
| 200 | 500 MSFT | DENY | `when` fails |
| 300 | 100 MSFT | DENY | `<` is strict: 100 is not small |
