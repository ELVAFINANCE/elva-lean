// The rule of Elva.lean in JavaScript. An example, not the code of Elva's server.
export const SETTLEMENT_WINDOW = 180;

/** `submission` is { signature, acceptedAt }, the server's own record, or null. `seen` is the server's clock now. */
export function inTime(order, payment, submission, seen) {
  const paidAt = payment.blockTime ?? seen;
  if (paidAt < order.expiresAt) return true;
  return submission !== null && submission.signature === payment.signature &&
    submission.acceptedAt < order.expiresAt && paidAt < submission.acceptedAt + SETTLEMENT_WINDOW;
}

/** Check and write in one step in your database. Two requests can arrive at the same time. */
export const settles = ({ order, payment, submission, seen, orderUsed, paymentUsed }) =>
  !orderUsed && !paymentUsed && payment.lamports === order.lamports && payment.recipient === order.recipient &&
  payment.final && payment.succeeded && inTime(order, payment, submission, seen);
