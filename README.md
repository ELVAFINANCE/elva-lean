# Elva Lean

<p><img src="img/hero.png" alt="Is this order paid? Three models, 26 theorems, 15,678 test cases, no skipped proofs." width="100%"></p>

Small [Lean 4](https://lean-lang.org) models of how Elva reads and settles a payment. 26 theorems about them are proved.

- **`Reader.lean`** What does this Solana transaction pay, and to whom?
- **`Transcript.lean`** What does any other Solana transaction consist of?
- **`Elva.lean`** Does this payment settle this merchant order?

[Proof Explorer](https://www.elva.finance/proofs.html) · [Elva SDK](https://github.com/ELVAFINANCE/elva-sdk) · [Guides](https://github.com/ELVAFINANCE/elva-docs)

> **What this is not.** The proofs are about these models. They don't prove Elva's SDK or server, Redis, Solana or any wallet. They don't replace an audit.

## Reading a transaction

<p><img src="img/reader.png" alt="A plain Solana transfer of 150 bytes. Every byte belongs to a part: header, accounts, block hash and the step that pays 0.01 SOL." width="100%"></p>

A wallet signs bytes, not words. So the first question is what those bytes say.

| Theorem | What it says |
| --- | --- |
| `every_byte_accounted_for` | What was read, written down again, is every byte. Nothing can be hidden |
| `one_form_only` | Two different messages are never read as the same one |
| `one_transfer_only` | Exactly one step moves money. All others only set the fee |
| `amount_is_in_the_bytes` | The amount is the eight bytes after the four that say "transfer" |
| `only_the_sender_signs` | One signature is needed, from the wallet that pays |
| `priority_fee_is_limited` | The priority fee is never above the limit |
| `plain_payment_accepted` | A plain payment between two different wallets is read correctly |
| `shortest_length_only` | A length has one valid form. The others need this |

Before version 0.7.1 the SDK accepted some malformed messages. The first theorem doesn't hold for such a reader.

## Any other transaction

[Transaction check](https://www.elva.finance/inspect.html) explains swaps, airdrops and everything else before you sign. `Transcript.lean` describes how it splits a message: legacy, version 0 with lookup tables, and version 1.

| Theorem | What it says |
| --- | --- |
| `every_byte_shown` | The parts, one after the other, are the whole message |
| `every_byte_once` | Each byte is in one part, and in no other |
| `every_step_shown` | As many steps are shown as the message says it has |
| `every_account_listed` | A step can't name an account that isn't listed |
| `no_two_look_the_same` | Two different messages never have the same parts |
| `every_sound_message_read` | Whatever fits the format, as the model describes it, is read |

The last one matters as much as the others. A reader that refuses everything would keep the first five.

These theorems say what the bytes are. What a program does with them isn't covered.

## Settling an order

<p><img src="img/rules.png" alt="One settlement per order, one order per payment, exact amount, correct recipient, in time, final." width="100%"></p>

A payment settles an order only if all of this is true:

1. The order isn't settled yet.
2. The payment hasn't settled another order.
3. The amount is exact, in lamports.
4. The recipient is the wallet of the order.
5. The payment is in time.
6. The payment succeeded and is final.

<p><img src="img/time.png" alt="A payment before the expiry second counts. After it, a payment counts only if the server accepted the same signed transaction before expiry, less than 180 seconds earlier." width="100%"></p>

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

All 26 rest on `propext` and `Quot.sound` only, which belong to Lean's standard logic.

## Look at them

The [Proof Explorer](https://www.elva.finance/proofs.html) shows each rule with its Lean source and what was tested in the code.

<p><a href="https://www.elva.finance/proofs.html"><img src="img/explorer.webp" alt="The Proof Explorer on Elva’s website: six of six rules proved in the model, six of six passed in tests of the code." width="100%"></a></p>

## Check the proofs

1. [Install Lean](https://lean-lang.org/install/). The version is in `lean-toolchain`.
2. Run the check. On Windows, use Git Bash.

```
git clone https://github.com/ELVAFINANCE/elva-lean.git
cd elva-lean
bash check.sh
```

It builds all models with warnings treated as errors. Then it compares their axioms and decisions with the files in `expected/`.

## Test your own code against the model

<p><img src="img/compare.png" alt="The model and Elva’s payment code answer the same 4,224 cases without a difference." width="100%"></p>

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

`expected/reader-cases.jsonl` holds 6,994 messages, most of them damaged in one place, with what the reader model makes of them. The [Elva SDK](https://github.com/ELVAFINANCE/elva-sdk) is public, so you can repeat this comparison: run `npm ci` and `npm test` there.

`expected/transcript-cases.jsonl` holds 4,460 more, in all three formats, with the lengths of their parts. The website's code is compared with them in its own tests, which aren't public.

## What the model of settling assumes

- One ledger that only grows, and one change at a time.
- Order numbers are unique.
- The caller tells the truth about the payment, its time and its finality.
- All times come from clocks that agree.

## Change it

Lean checks that a proof is right. It can't tell whether a theorem still says what you want, so read every changed statement. If a change is intended, run `bash check.sh --update` and look at the difference in `expected/`.

MIT license. Report problems as described in [SECURITY.md](SECURITY.md).
