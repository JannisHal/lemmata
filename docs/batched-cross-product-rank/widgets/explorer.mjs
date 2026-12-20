// Use the nine-term certificate over Q[s]/(3s^2 + 1) and F_7, F_13, F_19.
// Over F_5 use Derksen's five-term identity separately for each column.

const W9 = [2n, -1n, -1n, -1n, -1n, -1n, -1n, -1n, -1n];

// Each entry [c0, c1] represents c0 + c1*s with 3s^2 + 1 = 0.
const A9 = [
  [[2n, 0n], [0n, 0n], [0n, 0n]],
  [[2n, 0n], [0n, 0n], [2n, 0n]],
  [[2n, 0n], [0n, 0n], [-2n, 0n]],
  [[2n, 0n], [2n, 0n], [0n, 2n]],
  [[2n, 0n], [-1n, 3n], [0n, 2n]],
  [[2n, 0n], [-1n, -3n], [0n, 2n]],
  [[2n, 0n], [-2n, 0n], [0n, -2n]],
  [[2n, 0n], [1n, -3n], [0n, -2n]],
  [[2n, 0n], [1n, 3n], [0n, -2n]],
];

const B9 = [
  [[0n, 0n], [0n, 0n], [4n, 0n], [0n, 0n], [0n, 0n], [4n, 0n]],
  [[0n, 0n], [6n, 0n], [4n, 0n], [0n, 0n], [0n, 0n], [-2n, 0n]],
  [[0n, 0n], [-6n, 0n], [4n, 0n], [0n, 0n], [0n, 0n], [-2n, 0n]],
  [[4n, 0n], [0n, -6n], [0n, 0n], [0n, 6n], [0n, -4n], [2n, 0n]],
  [[-2n, -6n], [0n, -6n], [0n, 0n], [-3n, -3n], [-2n, 2n], [2n, 0n]],
  [[-2n, 6n], [0n, -6n], [0n, 0n], [3n, -3n], [2n, 2n], [2n, 0n]],
  [[-4n, 0n], [0n, 6n], [0n, 0n], [0n, 6n], [0n, -4n], [2n, 0n]],
  [[2n, 6n], [0n, 6n], [0n, 0n], [-3n, -3n], [-2n, 2n], [2n, 0n]],
  [[2n, -6n], [0n, 6n], [0n, 0n], [3n, -3n], [2n, 2n], [2n, 0n]],
];

const C9 = [
  [[0n, 0n], [0n, 0n], [0n, 0n], [-4n, 0n], [4n, 0n], [0n, 0n]],
  [[6n, 0n], [0n, 0n], [0n, 0n], [-4n, 0n], [-2n, 0n], [0n, 0n]],
  [[-6n, 0n], [0n, 0n], [0n, 0n], [-4n, 0n], [-2n, 0n], [0n, 0n]],
  [[0n, -6n], [-4n, 0n], [0n, 6n], [0n, 0n], [2n, 0n], [0n, 4n]],
  [[0n, -6n], [2n, 6n], [-3n, -3n], [0n, 0n], [2n, 0n], [2n, -2n]],
  [[0n, -6n], [2n, -6n], [3n, -3n], [0n, 0n], [2n, 0n], [-2n, -2n]],
  [[0n, 6n], [4n, 0n], [0n, 6n], [0n, 0n], [2n, 0n], [0n, 4n]],
  [[0n, 6n], [-2n, -6n], [-3n, -3n], [0n, 0n], [2n, 0n], [2n, -2n]],
  [[0n, 6n], [-2n, 6n], [3n, -3n], [0n, 0n], [2n, 0n], [-2n, -2n]],
];

// Evaluation P_i(ω^r) corresponding to each certificate row after the change of basis.
const EVALUATIONS = [
  [2, 0], [2, 2], [2, 1],
  [0, 0], [0, 1], [0, 2],
  [1, 0], [1, 2], [1, 1],
];

export const FIELDS = [
  { id: "C", p: null, s: null, inv96: null },
  { id: "F5", p: 5n, s: null, inv96: null },
  { id: "F7", p: 7n, s: 3n, inv96: 3n },
  { id: "F13", p: 13n, s: 2n, inv96: 8n },
  { id: "F19", p: 19n, s: 5n, inv96: 1n },
];

const DEFAULT_INPUTS = {
  u: [1, 1, 2],
  x0: [2, -1, 1],
  x1: [1, 2, -1],
};

const MINUS = "\u2212";

function mod(x, p) {
  return ((x % p) + p) % p;
}

function fmtSignedBig(n) {
  return n < 0n ? `${MINUS}${-n}` : `${n}`;
}

function fmtRat3(num) {
  if (num === 0n) return "0";
  const neg = num < 0n;
  const a = neg ? -num : num;
  const body = a % 3n === 0n ? `${a / 3n}` : `${a}/3`;
  return neg ? `${MINUS}${body}` : body;
}

function fmtQsText(rNum, rDen, sCoeff) {
  const hasR = rNum !== 0n;
  const hasS = sCoeff !== 0n;
  if (!hasR && !hasS) return "0";
  let out = "";
  if (hasR) out += rDen === 1n ? fmtSignedBig(rNum) : fmtRat3(rNum);
  if (hasS) {
    const neg = sCoeff < 0n;
    const absS = neg ? -sCoeff : sCoeff;
    const coeffStr = absS === 1n ? "" : `${absS}`;
    out += hasR ? (neg ? ` ${MINUS} ${coeffStr}s` : ` + ${coeffStr}s`) : `${neg ? MINUS : ""}${coeffStr}s`;
  }
  return out;
}

function h(tag, props, ...children) {
  const node = document.createElement(tag);
  if (props) {
    for (const [k, v] of Object.entries(props)) {
      if (v === undefined || v === null || v === false) continue;
      if (k === "className") node.className = v;
      else if (k === "dataset") Object.assign(node.dataset, v);
      else node.setAttribute(k, String(v));
    }
  }
  for (const ch of children) {
    if (ch !== undefined && ch !== null && ch !== false) node.append(ch);
  }
  return node;
}

// Render exact element (rNum / rDen) + sCoeff * s into a DocumentFragment.
// rDen is either 1n or 3n. Highlights the s-term when nonzero.
function renderQs(rNum, rDen, sCoeff) {
  const frag = document.createDocumentFragment();
  const hasR = rNum !== 0n;
  const hasS = sCoeff !== 0n;
  if (!hasR && !hasS) {
    frag.append("0");
    return frag;
  }
  if (hasR) {
    frag.append(rDen === 1n ? fmtSignedBig(rNum) : fmtRat3(rNum));
  }
  if (hasS) {
    const neg = sCoeff < 0n;
    const absS = neg ? -sCoeff : sCoeff;
    const coeffStr = absS === 1n ? "" : `${absS}`;
    const sSpan = h("span", { className: "bcp-sterm" });
    if (hasR) {
      sSpan.append(neg ? ` ${MINUS} ` : " + ", coeffStr, h("i", null, "s"));
    } else {
      sSpan.append(neg ? MINUS : "", coeffStr, h("i", null, "s"));
    }
    frag.append(sSpan);
  }
  return frag;
}

// Coefficients of z in Derksen's identity for 2 det(u, x, z).
// In F_5 the inverse of 2 is 3.
function derksenMod5([a, b, c], [x, y, z]) {
  const p1 = (b + c) * (x - y);
  const p2 = (c - b) * (x + y);
  const p3 = (a + b) * (y - z);
  const p4 = (a - b) * (y + z);
  const p5 = b * (z - x);
  return [p1 - p2 + 2n * p5, p1 + p2 + p3 - p4, p3 + p4 + 2n * p5]
    .map(v => mod(3n * v, 5n));
}

export function computeExact(field, uInt, x0Int, x1Int) {
  const u = uInt.map(BigInt);
  const x0 = x0Int.map(BigInt);
  const x1 = x1Int.map(BigInt);
  const x = [x0[0], x1[0], x0[1], x1[1], x0[2], x1[2]];

  const cross = (a, b) => [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0],
  ];

  if (field.id === "F5") {
    const r0 = derksenMod5(u, x0);
    const r1 = derksenMod5(u, x1);
    const d0 = cross(u, x0);
    const d1 = cross(u, x1);
    const exactMatch =
      r0.every((v, i) => v === mod(d0[i], field.p)) &&
      r1.every((v, i) => v === mod(d1[i], field.p));
    return { kind: "F5", r0, r1, exactMatch };
  }

  if (!field.p) {
    // Exact arithmetic in Q[s]/(3s^2 + 1)
    const rows = [];
    const outR = [0n, 0n, 0n, 0n, 0n, 0n]; // scaled by 9 * 96 = 864
    const outS = [0n, 0n, 0n, 0n, 0n, 0n]; // scaled by 3 * 96 = 288
    let nonzeroS = 0;

    for (let j = 0; j < 9; j++) {
      let a0 = 0n, a1 = 0n, b0 = 0n, b1 = 0n;
      for (let i = 0; i < 3; i++) {
        a0 += A9[j][i][0] * u[i];
        a1 += A9[j][i][1] * u[i];
      }
      for (let i = 0; i < 6; i++) {
        b0 += B9[j][i][0] * x[i];
        b1 += B9[j][i][1] * x[i];
      }
      // p_j = (a0 + a1*s)(b0 + b1*s) = (3*a0*b0 - a1*b1)/3 + (a0*b1 + a1*b0)*s
      const p0Num = 3n * a0 * b0 - a1 * b1; // over 3
      const p1 = a0 * b1 + a1 * b0;         // integer
      if (p1 !== 0n) nonzeroS++;

      for (let c = 0; c < 6; c++) {
        const c0 = C9[j][c][0], c1 = C9[j][c][1];
        outR[c] += W9[j] * (3n * p0Num * c0 - 3n * p1 * c1);
        outS[c] += W9[j] * (p0Num * c1 + 3n * p1 * c0);
      }

      rows.push({ j, w: W9[j], a0, a1, b0, b1, p0Num, p1 });
    }

    const r0 = [outR[0] / 864n, outR[2] / 864n, outR[4] / 864n];
    const r1 = [outR[1] / 864n, outR[3] / 864n, outR[5] / 864n];
    const d0 = cross(u, x0);
    const d1 = cross(u, x1);
    const exactMatch =
      outS.every((v) => v === 0n) &&
      outR.every((v) => v % 864n === 0n) &&
      r0.every((v, i) => v === d0[i]) &&
      r1.every((v, i) => v === d1[i]);

    return { kind: "C", rows, r0, r1, exactMatch, nonzeroS };
  }

  // Exact arithmetic in F_p
  const { p, s, inv96 } = field;
  const rows = [];
  const out = [0n, 0n, 0n, 0n, 0n, 0n];

  for (let j = 0; j < 9; j++) {
    let lu = 0n, lx = 0n;
    for (let i = 0; i < 3; i++) {
      lu = mod(lu + (A9[j][i][0] + A9[j][i][1] * s) * u[i], p);
    }
    for (let i = 0; i < 6; i++) {
      lx = mod(lx + (B9[j][i][0] + B9[j][i][1] * s) * x[i], p);
    }
    const prod = mod(lu * lx, p);
    const term = mod(W9[j] * inv96 * prod, p);
    for (let c = 0; c < 6; c++) {
      out[c] = mod(out[c] + term * (C9[j][c][0] + C9[j][c][1] * s), p);
    }
    rows.push({ j, w: W9[j], lu, lx, prod });
  }

  const r0 = [out[0], out[2], out[4]];
  const r1 = [out[1], out[3], out[5]];
  const d0 = cross(u, x0).map((v) => mod(v, p));
  const d1 = cross(u, x1).map((v) => mod(v, p));
  const exactMatch =
    r0.every((v, i) => v === d0[i]) &&
    r1.every((v, i) => v === d1[i]);

  return { kind: "Fp", p, rows, r0, r1, exactMatch };
}

function fmtVec(vec, isMod) {
  const parts = vec.map((v) => (isMod ? `${v}` : fmtSignedBig(v)));
  return `(${parts.join(", ")})`;
}

function render({ model, el }) {
  const state = {
    u: [...DEFAULT_INPUTS.u],
    x0: [...DEFAULT_INPUTS.x0],
    x1: [...DEFAULT_INPUTS.x1],
  };

  let rng = 0x5f3759df;
  const nextRand = () => {
    rng = (Math.imul(rng, 1664525) + 1013904223) >>> 0;
    return (rng % 7) - 3; // [-3, 3]
  };

  const root = h("div", { className: "bcp-calc" });

  // Field and the parameter of the nine-term formula.
  const top = h("div", { className: "bcp-top" });
  const titleEl = h("div", { className: "bcp-title" }, "Cross products by field");
  const fieldRow = h("div", { className: "bcp-field-row" });
  const fieldGroup = h("div", { className: "bcp-seg", role: "group", "aria-label": "Field K" });
  const fieldBtns = new Map();
  for (const f of FIELDS) {
    const btn = h("button", {
      type: "button", className: "bcp-seg-btn",
      "aria-label": f.p ? `Field with ${f.p} elements` : "Complex numbers",
    }, f.p ? "𝔽" : "ℂ");
    if (f.p) btn.append(h("sub", null, String(f.p)));
    btn.addEventListener("click", () => model.set("field", f.id));
    fieldGroup.append(btn);
    fieldBtns.set(f.id, btn);
  }
  const paramReadout = h("div", { className: "bcp-param" });
  fieldRow.append(fieldGroup, paramReadout);
  top.append(titleEl, fieldRow);

  // Coordinate inputs.
  const inputsSec = h("div", { className: "bcp-sec bcp-inputs-sec" });
  const vecGrid = h("div", { className: "bcp-vec-grid" });
  const inputRefs = { u: [], x0: [], x1: [] };

  function makeVecGroup(key, caption, symNodes) {
    const grp = h("fieldset", { className: "bcp-vec" });
    const leg = h(
      "legend",
      { className: "bcp-vec-lbl" },
      h("span", { className: "bcp-vec-sym" }, ...symNodes),
      h("span", { className: "bcp-vec-cap" }, caption, h("span", null, " vector"))
    );
    const row = h("div", { className: "bcp-vec-row" });
    for (let i = 0; i < 3; i++) {
      const inp = h("input", {
        type: "number",
        required: true,
        step: "1",
        min: "-99",
        max: "99",
        value: String(state[key][i]),
        "aria-label": `${caption} vector coordinate ${i}`,
      });
      inp.addEventListener("input", update);
      inputRefs[key].push(inp);
      row.append(inp);
    }
    grp.append(leg, row);
    return grp;
  }

  vecGrid.append(
    makeVecGroup("u", "Shared", [h("i", null, "u")]),
    makeVecGroup("x0", "First", [h("i", null, "x"), h("sup", null, "(0)")]),
    makeVecGroup("x1", "Second", [h("i", null, "x"), h("sup", null, "(1)")])
  );

  const actionsRow = h("div", { className: "bcp-actions" });
  const randBtn = h("button", { type: "button", className: "bcp-btn-pill" }, "Randomize");
  const resetBtn = h("button", { type: "button", className: "bcp-btn-ghost" }, "Reset");

  const syncInputs = () => {
    for (const key of ["u", "x0", "x1"]) {
      for (let i = 0; i < 3; i++) inputRefs[key][i].value = String(state[key][i]);
    }
  };

  randBtn.addEventListener("click", () => {
    for (let tries = 0; tries < 8; tries++) {
      state.u = [nextRand(), nextRand(), nextRand()];
      state.x0 = [nextRand(), nextRand(), nextRand()];
      state.x1 = [nextRand(), nextRand(), nextRand()];
      if (state.u.some((v) => v !== 0) && state.x0.some((v) => v !== 0) && state.x1.some((v) => v !== 0)) break;
    }
    syncInputs();
    update();
  });

  resetBtn.addEventListener("click", () => {
    selected = null;
    state.u = [...DEFAULT_INPUTS.u];
    state.x0 = [...DEFAULT_INPUTS.x0];
    state.x1 = [...DEFAULT_INPUTS.x1];
    syncInputs();
    update();
  });

  actionsRow.append(h("span", { className: "bcp-instructions" }, "Integers −99 to 99"), randBtn, resetBtn);
  inputsSec.append(vecGrid, actionsRow);

  // Outputs and comparison with the direct cross products.
  const outputsSec = h("div", { className: "bcp-sec bcp-outputs-sec" });
  const outGrid = h("div", { className: "bcp-out-grid" });

  function output(column) {
    const value = h("span", { className: "bcp-out-val" });
    const expr = h("span", { className: "bcp-out-sym" },
      h("i", null, "u"), " × ", h("i", null, "x"), h("sup", null, `(${column})`), " ="
    );
    outGrid.append(h("div", { className: "bcp-out-col" }, expr, value));
    return value;
  }
  const outVal0 = output(0);
  const outVal1 = output(1);
  const outVerify = h("div", { className: "bcp-out-note", role: "status" });
  outputsSec.append(outGrid, outVerify);

  // Both bars use the same ten positions, regardless of the input values.
  const countSec = h("div", { className: "bcp-sec bcp-count-sec" });
  const saving = h("span", { className: "bcp-saving" });
  const countTitle = h("div", { className: "bcp-count-title" }, "Bilinear multiplications", saving);

  const indepRow = h("div", { className: "bcp-bar-row" });
  const indepSlots = h("div", { className: "bcp-slots" });
  for (let i = 0; i < 10; i++) {
    indepSlots.append(h("span", { className: "bcp-slot bcp-slot-indep", title: `Independent product ${i + 1} of 10` }));
  }
  indepRow.append(
    h("span", { className: "bcp-bar-lbl" }, "Independent"),
    indepSlots,
    h("span", { className: "bcp-bar-num" }, "10")
  );

  const sharedRow = h("div", { className: "bcp-bar-row" });
  const sharedSlots = h("div", { className: "bcp-slots" });
  let selected = null;
  const prodSlots = [];
  for (let j = 0; j < 9; j++) {
    const slot = h("button", {
      type: "button",
      className: "bcp-slot bcp-slot-shared",
      "aria-label": `Inspect product p_${j}`,
    }, String(j));
    slot.addEventListener("click", () => {
      selected = j;
      detailsEl.open = true;
      showSelection();
    });
    prodSlots.push(slot);
  }
  const savedSlot = h("span", { className: "bcp-slot bcp-slot-saved", title: "Saved 10th multiplication" });
  const sharedNum = h("span", { className: "bcp-bar-num bcp-bar-num-accent" });
  const tenSlots = Array.from({ length: 10 }, (_, i) =>
    h("span", { className: "bcp-slot bcp-slot-shared", title: `Column ${i < 5 ? 1 : 2}, product ${i % 5 + 1}` })
  );
  sharedRow.append(
    h("span", { className: "bcp-bar-lbl" }, "Shared input"),
    sharedSlots,
    sharedNum
  );

  const countNote = h("div", { className: "bcp-count-note", role: "status" });
  countSec.append(countTitle, indepRow, sharedRow, countNote);

  // Exact factors and products for the nine-term certificate.
  const detailsEl = h("details", { className: "bcp-details" });
  const summaryEl = h(
    "summary",
    { className: "bcp-summary" },
    h("span", null, "Factors and products"),
    h("span", { className: "bcp-chev", "aria-hidden": "true" })
  );
  const drawerBody = h("div", { className: "bcp-drawer-body" });

  const tableWrap = h("div", { className: "bcp-table-wrap" });
  const table = h("table", { className: "bcp-table" });
  const indexed = symbol => h("span", null, h("i", null, symbol), h("sub", null, h("i", null, "m")));
  const thead = h("thead", null, h("tr", null,
    h("th", { className: "col-row" }, h("i", null, "m")),
    h("th", { className: "col-eval" }, "(i, r)"),
    h("th", { className: "col-w" }, indexed("w")),
    h("th", { className: "col-num" }, indexed("a"), " · ", h("i", null, "u")),
    h("th", { className: "col-num" }, indexed("b"), " · ", h("i", null, "X")),
    h("th", { className: "col-prod" }, indexed("p"))
  ));
  const tbody = h("tbody");
  table.append(thead, tbody);
  tableWrap.append(table);

  const recombLine = h(
    "div",
    { className: "bcp-recomb" },
    "In the coordinates of the coefficient table, ",
    h("span", { className: "bcp-frac" },
      "(1/96) ∑ ", indexed("w"), " ", indexed("p"), " ", indexed("c")
    ),
    " gives both cross products."
  );

  drawerBody.append(tableWrap, recombLine);
  detailsEl.append(summaryEl, drawerBody);

  root.append(top, inputsSec, outputsSec, countSec, detailsEl);
  el.append(root);

  function showSelection() {
    for (let j = 0; j < prodSlots.length; j++) {
      prodSlots[j].setAttribute("aria-pressed", String(selected === j));
      tbody.rows[j].classList.toggle("is-selected", selected === j);
    }
    if (selected === null) {
      countNote.textContent = "Select a numbered product to see its factors.";
      return;
    }
    const [a, b, p] = tbody.rows[selected].querySelectorAll(".col-num, .col-prod");
    countNote.replaceChildren(h("span", { className: "bcp-equation" },
      h("i", null, "p"), h("sub", null, String(selected)), " = (", a.textContent,
      ")(", b.textContent, ") = ", p.textContent
    ));
  }

  function update() {
    const fieldId = model.get("field") || "C";
    const field = FIELDS.find((f) => f.id === fieldId) || FIELDS[0];

    for (const [id, btn] of fieldBtns) {
      btn.setAttribute("aria-pressed", String(id === field.id));
    }

    paramReadout.replaceChildren();
    if (!field.p) {
      paramReadout.append(
        h("i", null, "s"),
        " = ",
        h("i", null, "i"),
        "/√3  (",
        h("i", null, "s"),
        h("sup", null, "2"),
        ` = ${MINUS}1/3)`
      );
    } else if (field.id === "F5") {
      paramReadout.append(h("i", null, "s"), h("sup", null, "2"), " = 3 has no solution mod 5");
    } else {
      paramReadout.append(
        h("i", null, "s"),
        ` = ${field.s},  96`,
        h("sup", null, `${MINUS}1`),
        ` ≡ ${field.inv96} (mod ${field.p})`
      );
    }

    let valid = true;
    for (const [key, inputs] of Object.entries(inputRefs)) {
      inputs.forEach((input, i) => {
        const value = input.valueAsNumber;
        const ok = input.validity.valid && Number.isInteger(value);
        input.setAttribute("aria-invalid", String(!ok));
        if (ok) state[key][i] = value;
        else valid = false;
      });
    }
    outGrid.hidden = countSec.hidden = !valid;
    detailsEl.hidden = !valid || field.id === "F5";
    if (!valid) {
      outVal0.textContent = outVal1.textContent = "";
      outVerify.textContent = "Enter a whole number from −99 to 99 in each coordinate.";
      return;
    }

    const res = computeExact(field, state.u, state.x0, state.x1);

    // Update prominent cross-product outputs
    outVal0.textContent = fmtVec(res.r0, !!field.p);
    outVal1.textContent = fmtVec(res.r1, !!field.p);

    outVerify.replaceChildren();
    if (res.kind === "F5") {
      outVerify.textContent = res.exactMatch
        ? "Five products per column using Derksen’s formula (exact match mod 5)."
        : "Mismatch mod 5.";
      selected = null;
      saving.textContent = "No saving";
      sharedSlots.replaceChildren(...tenSlots);
      sharedNum.textContent = "10";
      countNote.textContent = "The only squares mod 5 are 0, 1 and 4. Theorem 1 rules out nine products.";
      return;
    }
    saving.textContent = "1 saved";
    if (sharedSlots.firstChild !== prodSlots[0]) sharedSlots.replaceChildren(...prodSlots, savedSlot);
    sharedNum.textContent = "9";
    if (!res.exactMatch) {
      outVerify.textContent = "The recombination differs from the direct calculation.";
    } else if (res.kind === "C") {
      outVerify.append("Both outputs are an exact match. ", `${res.nonzeroS} of 9 products contain `,
        h("i", null, "s"), ". All imaginary terms cancel.");
    } else {
      outVerify.textContent = `Both outputs are an exact match modulo ${res.p}.`;
    }

    // Update collapsible 9-row table
    tbody.replaceChildren();
    for (let j = 0; j < 9; j++) {
      const row = res.rows[j];
      const tr = h("tr", {
        className: j === 3 || j === 6 ? "bcp-group-start" : "",
      });

      tr.append(
        h("td", { className: "col-row" }, String(j)),
        h("td", { className: "col-eval" }, `(${EVALUATIONS[j].join(", ")})`),
        h("td", { className: "col-w" }, row.w > 0n ? `+${row.w}` : `${MINUS}${-row.w}`)
      );

      if (res.kind === "C") {
        const tdA = h("td", { className: "col-num" });
        tdA.append(renderQs(row.a0, 1n, row.a1));
        const tdB = h("td", { className: "col-num" });
        tdB.append(renderQs(row.b0, 1n, row.b1));
        const tdP = h("td", { className: "col-prod" });
        tdP.append(renderQs(row.p0Num, 3n, row.p1));
        tr.append(tdA, tdB, tdP);
      } else {
        tr.append(
          h("td", { className: "col-num" }, String(row.lu)),
          h("td", { className: "col-num" }, String(row.lx)),
          h("td", { className: "col-prod" }, String(row.prod))
        );
      }
      const product = res.kind === "C" ? fmtQsText(row.p0Num, 3n, row.p1) : String(row.prod);
      prodSlots[j].title = `Product ${j} = ${product}`;
      tbody.append(tr);
    }
    showSelection();
  }

  model.on("change:field", update);
  update();
}

export default { render };
