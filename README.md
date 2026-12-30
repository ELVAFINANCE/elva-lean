# Elva Lean

A small [Lean 4](https://lean-lang.org) model of one decision: does this Solana payment settle this merchant order? Twelve theorems about it are proved.

> **What this is not.** The proofs are about the model in `Elva.lean`. They don't prove Elva's server, Redis, Solana or any wallet. They don't replace an audit.

## The rules

A payment settles an order only if all of this is true:

1. The order isn't settled yet.
2. The payment hasn't settled another order.
3. The amount is exact, in lamports.
4. The recipient is the wallet of the order.
5. The payment is in time.
6. The payment succeeded and is final.

**In time** means that the payment was made before the expiry second begins. Or the server accepted exactly this signed transaction before the expiry second, and the payment was made less than 180 seconds after that.

| Theorem | What it says |
| --- | --- |
| `no_double_settlement` | A settled order can't be settled again |
| `no_transaction_replay` | A payment can't settle a second order |
| `exact_payment_amount` | What settles has the exact amount |
| `correct_recipient` | What settles went to the right wallet |
| `expired_order_rejected` | A late payment without a timely submission is refused |
| `settlement_requires_finality` | What settles succeeded and is final |
| `settled_only_in_time` | What settles was in time |
| `expiry_second_rejected` | The expiry second itself is too late |
| `late_submission_never_covers` | A late submission is no evidence |
| `settlement_window_is_a_limit` | Nothing settles at expiry plus 180 seconds or later |
| `check_time_is_irrelevant` | With a block time, the moment of checking doesn't matter |
| `timely_payment_settles` | A correct payment in time is accepted |

They rest on `propext` and `Quot.sound` only, which belong to Lean's standard logic.

## Check the proofs

1. [Install Lean](https://lean-lang.org/install/). The version is in `lean-toolchain`.
2. Run the check. On Windows, use Git Bash.

```
git clone https://github.com/ELVAFINANCE/elva-lean.git
cd elva-lean
bash check.sh
```

It builds the model with warnings treated as errors. Then it compares the axioms and the decisions of the model with the files in `expected/`.

## Test your own code against the model

`expected/cases.jsonl` holds 4,224 cases with the decision of the model. Each line is a list:

```
[orderUsed, paymentUsed, lamports, recipient, final, succeeded, blockTime, seen, submittedSignature, submittedAt, settles]
```

The order costs 1000 lamports, pays to `"shop"` and expires at second 60. The payment's signature is `"tx"`. `seen` is when the server looks, and is used only if `blockTime` is `null`.

`examples/rule.mjs` is the rule in a few lines of JavaScript, and `examples/check.mjs` tests it with every case:

```
node examples/check.mjs
```

This example isn't the code of Elva's server, which isn't public. Elva runs the same cases against that code in its own tests. You can't repeat that part from this repository.

## What the model assumes

- One ledger that only grows, and one change at a time.
- Order numbers are unique.
- The caller tells the truth about the payment, its time and its finality.
- All times come from clocks that agree.

## Change it

Lean checks that a proof is right. It can't tell whether a theorem still says what you want, so read every changed statement. If a change is intended, run `bash check.sh --update` and look at the difference in `expected/`.

MIT license. Report problems as described in [SECURITY.md](SECURITY.md).
