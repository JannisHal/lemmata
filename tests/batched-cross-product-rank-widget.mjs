// Run with node tests/batched-cross-product-rank-widget.mjs
import assert from "node:assert/strict";
import {test} from "node:test";
import {FIELDS, computeExact} from "../docs/batched-cross-product-rank/widgets/explorer.mjs";

// Compare the widget's decompositions with the defining coordinate formula.
// All inputs are integers in [-99, 99], so these products are exact.
function check(field, u, x0, x1) {
  const cross = x => [0, 1, 2].map(i => {
    const j = (i + 1) % 3, k = (i + 2) % 3;
    const v = BigInt(u[j] * x[k] - u[k] * x[j]);
    return field.p ? (v % field.p + field.p) % field.p : v;
  });
  const result = computeExact(field, u, x0, x1);
  const context = `${field.id}, u=(${u}), x0=(${x0}), x1=(${x1})`;
  assert.deepEqual([result.r0, result.r1], [cross(x0), cross(x1)], context);
  // Over C this also checks that the s terms cancel before division.
  assert.ok(result.exactMatch, context);
}

test("the five fields use the intended decompositions", () => {
  assert.deepEqual(FIELDS.map(f => [f.id, f.p]), [
    ["C", null], ["F5", 5n], ["F7", 7n], ["F13", 13n], ["F19", 19n],
  ]);
  for (const field of FIELDS) {
    const result = computeExact(field, [1, 1, 2], [2, -1, 1], [1, 2, -1]);
    if (field.id === "F5") assert.equal(result.kind, "F5");
    else assert.equal(result.rows.length, 9);
  }
});

for (const field of FIELDS) {
  test(`${field.id} on zero and basis vectors, separately and together`, () => {
    // With one column zero these inputs probe all 3 × 6 × 6 coefficients.
    const vectors = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]];
    for (const u of vectors) for (const x of vectors) for (const y of vectors)
      check(field, u, x, y);
  });

  test(`${field.id} on 200 reproducible signed inputs`, () => {
    let seed = 123456;
    const vector = () => Array.from({length: 3}, () => {
      seed = (48271 * seed) % 2147483647;
      return seed % 199 - 99;
    });
    for (let i = 0; i < 200; i++) check(field, vector(), vector(), vector());
  });
}

test("every pair (u, x) in F5³ × F5³ in each output column", () => {
  const field = FIELDS.find(f => f.id === "F5");
  const vector = i => [i % 5, Math.floor(i / 5) % 5, Math.floor(i / 25)];
  // A cyclic shift covers all vectors in each column and keeps the columns distinct.
  for (let i = 0; i < 125; i++) for (let j = 0; j < 125; j++)
    check(field, vector(i), vector(j), vector((j + 1) % 125));
});
