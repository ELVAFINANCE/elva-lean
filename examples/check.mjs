// Gives every case of the model to rule.mjs. Replace the import with your own function to test yours.
import { readFileSync } from "node:fs";
import { settles } from "./rule.mjs";

const lines = readFileSync(new URL("../expected/cases.jsonl", import.meta.url), "utf8").trim().split("\n");
const order = { lamports: 1000, recipient: "shop", expiresAt: 60 };
let wrong = 0;
for (const line of lines) {
  const [orderUsed, paymentUsed, lamports, recipient, final, succeeded, blockTime, seen, signature, acceptedAt, expected] = JSON.parse(line);
  const got = settles({
    order, orderUsed, paymentUsed, seen,
    payment: { signature: "tx", lamports, recipient, final, succeeded, blockTime },
    submission: signature === null ? null : { signature, acceptedAt },
  });
  if (got !== expected && wrong++ < 5) console.error(`Expected ${expected}, got ${got}: ${line}`);
}
console.log(`${lines.length - wrong} of ${lines.length} cases agree with the model.`);
process.exitCode = wrong ? 1 : 0;
