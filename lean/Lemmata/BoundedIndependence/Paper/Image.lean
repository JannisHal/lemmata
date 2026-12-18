module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Circuit
public import Lemmata.BoundedIndependence.LPPCP.Proximity.Parity
public import Mathlib

/-!
# Proofs of proximity for parity images of circuit languages

Let `W ⊆ {0,1}^m` be the language of a circuit with witness bits, and let `B` be a system of `M`
parity checks on `m` bits. The image `B(W) = {B z : z ∈ W}` has a six-local presentation: the
circuit's gates on a hidden copy of `z`, running parities of the rows of `B`, and one equation per
output bit. The proximity theorem for presentations then gives a seven-query verifier for `B(W)`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset

namespace Paper
namespace Image
open LPPCP LPPCP.Near

variable {M m w G : ℕ} (C : Circuit m w G) (B : System m M)

/-- Addresses: the output word, the circuit's addresses on the hidden word, and running
parities `(j, i)`, the parity of row `j` of `B` on the first `i+1` bits of the hidden word. -/
abbrev Addr (M m w G : ℕ) := Fin M ⊕ Gates.Addr m w G ⊕ (Fin M × Fin m)

/-- The prefix of a row. -/
def pre (S : Mask m) (i : ℕ) : Mask m := S.filter fun i' => i'.val < i

lemma pre_zero (S : Mask m) : pre S 0 = ∅ := by ext; simp [pre]

lemma pre_full (S : Mask m) : pre S m = S := by ext i; simp [pre, i.isLt]

lemma pre_succ (S : Mask m) (i : Fin m) :
    pre S (i.val+1) = if i ∈ S then insert i (pre S i.val) else pre S i.val := by
  ext i'
  by_cases h : i ∈ S
  · simp only [pre, h, if_true, mem_insert, mem_filter]
    constructor
    · rintro ⟨hs, hl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
      · exact .inr ⟨hs, hl⟩
      · exact .inl (Fin.ext hl)
    · rintro (rfl | ⟨hs, hl⟩)
      · exact ⟨h, Nat.lt_succ_self _⟩
      · exact ⟨hs, hl.trans (Nat.lt_succ_self _)⟩
  · simp only [pre, h, if_false, mem_filter]
    constructor
    · rintro ⟨hs, hl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
      · exact ⟨hs, hl⟩
      · exact (h (by rw [show i = i' from Fin.ext hl.symm]; exact hs)).elim
    · rintro ⟨hs, hl⟩; exact ⟨hs, hl.trans (Nat.lt_succ_self _)⟩

lemma parity_pre_succ (S : Mask m) (i : Fin m) (z : Cube m) :
    parity (pre S (i.val+1)) z = (parity (pre S i.val) z ^^ (decide (i ∈ S) && z i)) := by
  rw [pre_succ]
  by_cases h : i ∈ S
  · have hi : i ∉ pre S i.val := by simp [pre]
    simp only [h, if_true, decide_true, Bool.true_and]
    rw [parity_insert hi, Bool.xor_comm]
  · simp [h]

/-- The events: the circuit's gate and output rows, the running parities, the output equations
and the marks of the output bits. -/
abbrev Events (M m G k : ℕ) := Option (Fin G) ⊕ (Fin M × Fin m) ⊕ Fin M ⊕ Tags M k

def hidden (a : Gates.Addr m w G) : Addr M m w G := .inr (.inl a)
def run (j : Fin M) (i : Fin m) : Addr M m w G := .inr (.inr (j, i))
def zbit (i : Fin m) : Addr M m w G := hidden (.inl i)

/-- The row of an event. -/
def row (hm : 0 < m) {k : ℕ} : Events M m G k → Row (Addr M m w G)
  | .inl e => ⟨hidden ∘ (Gates.row C (.inl e)).addr, (Gates.row C (.inl e)).ok⟩
  | .inr (.inl (j, i)) =>
      if h : i.val = 0 then
        .three (run j i) (zbit i) (zbit i) fun a x _ => decide (a = (decide (i ∈ B j) && x))
      else
        .three (run j i) (run j ⟨i.val-1, by omega⟩) (zbit i)
          fun a b x => decide (a = (b ^^ (decide (i ∈ B j) && x)))
  | .inr (.inr (.inl j)) => .same (.inl j) (run j ⟨m-1, by omega⟩)
  | .inr (.inr (.inr t)) => ⟨fun _ => .inl t.1, fun _ => true⟩

/-- The presentation of `B(W)`. -/
def system (hM : 0 < M) (hm : 0 < m) : Marked M where
  X := Addr M m w G
  E := Events M m G (G+1+m)
  T := rowTest (row C B hm)
  pin := Sum.inl
  k := G+1+m
  pos := by omega
  tag := ⟨fun t => .inr (.inr (.inr t)), fun a b h => by simpa using h⟩
  marked _ := rfl
  density := by
    simp only [Events, Tags, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin]
    nlinarith [Nat.le_mul_of_pos_left (G+1+m) hM]

/-- The intended assignment for a hidden word `z` with witness `u`. -/
def honest (z : Cube m) (u : Cube w) : Addr M m w G → Bool :=
  Sum.elim (eval B z) (Sum.elim (Gates.pack z u (C.trace z u))
    fun p => parity (pre (B p.1) (p.2.val+1)) z)

lemma describes (hM : 0 < M) (hm : 0 < m) :
    (system C B hM hm).Describes
      (fun z' => ∃ z u, C.reject z u = false ∧ eval B z = z') := by
  intro z'
  constructor
  · rintro ⟨z, u, hu, rfl⟩
    refine ⟨honest C B z u, ?_, rfl⟩
    change ∀ e, (row C B hm e).eval _ = true
    rintro (e | ⟨j, i⟩ | j | t)
    · have h := (Gates.test_iff C z u (C.trace z u) e).mpr (by
        cases e with
        | none => exact hu
        | some i => rw [Circuit.fail, Circuit.trace, Bool.xor_self])
      exact h
    · by_cases h0 : i.val = 0
      · have hp' : parity (pre (B j) (i.val+1)) z = (decide (i ∈ B j) && z i) := by
          rw [parity_pre_succ, h0, pre_zero, parity_empty, Bool.false_xor]
        simp only [row, h0, dif_pos, Row.eval_three]
        simp only [honest, run, zbit, hidden, Sum.elim_inr, Sum.elim_inl, Gates.pack]
        simp [hp']
      · simp only [row, h0, dif_neg, not_false_eq_true, Row.eval_three]
        have hp := parity_pre_succ (B j) i z
        have hi : (⟨i.val-1, by omega⟩ : Fin m).val + 1 = i.val := by simp; omega
        simp only [honest, run, zbit, hidden, Sum.elim_inr, Sum.elim_inl, Gates.pack, hi]
        simp [hp]
    · simp only [row, Row.eval_same, honest, run, Sum.elim_inl, Sum.elim_inr]
      have : ((⟨m-1, by omega⟩ : Fin m).val + 1) = m := by simp; omega
      rw [this, pre_full]; rfl
    · rfl
  · rintro ⟨a₀, ha, rfl⟩
    let a : Addr M m w G → Bool := a₀
    have hrow (e : Events M m G (G+1+m)) : (row C B hm e).eval a = true := ha e
    let z : Cube m := fun i => a (zbit i)
    let u : Cube w := fun i => a (hidden (.inr (.inl i)))
    let t : Cube G := fun i => a (hidden (.inr (.inr i)))
    have he : Gates.pack z u t = a ∘ hidden := by
      funext i; rcases i with _ | _ | _ <;> rfl
    have hh (e) : C.fail z u t e = false := by
      apply (Gates.test_iff C z u t e).mp
      rw [he]; exact hrow (.inl e)
    have ht := C.trace_unique z u t (fun i => hh (some i))
    refine ⟨z, u, ?_, ?_⟩
    · have ho := hh none; rw [ht] at ho; exact ho
    · -- the running parities
      have hrun (j : Fin M) : ∀ (i : ℕ) (hi : i < m),
          a (run j ⟨i, hi⟩) = parity (pre (B j) (i+1)) z := by
        intro i
        induction i with
        | zero =>
          intro hi
          have h := hrow (.inr (.inl (j, ⟨0, hi⟩)))
          simp only [row, dif_pos] at h
          rw [Row.eval_three] at h
          have hp := parity_pre_succ (B j) ⟨0, hi⟩ z
          simp only [pre_zero, parity_empty, Bool.false_xor] at hp
          rw [hp]; simpa using h
        | succ i ih =>
          intro hi
          have h := hrow (.inr (.inl (j, ⟨i+1, hi⟩)))
          simp only [row, Nat.add_one_ne_zero, dite_eq_right, not_false_eq_true,
            Nat.add_sub_cancel, dif_neg] at h
          rw [Row.eval_three] at h
          have hp := parity_pre_succ (B j) ⟨i+1, hi⟩ z
          rw [hp, ← ih (by omega)]; simpa using h
      funext j
      have hf := (Row.eval_same _ _ _).mp (hrow (.inr (.inr (.inl j))))
      have hm' : m - 1 < m := by omega
      change eval B z j = a (Sum.inl j)
      rw [hf, hrun j (m-1) hm', show m - 1 + 1 = m by omega, pre_full]; rfl

lemma size (hM : 0 < M) (hm : 0 < m) :
    2 * (system C B hM hm).size ≤ (M+m+w+G+1)^4 := by
  change 2 * (Fintype.card (Events M m G (G+1+m)) + Fintype.card (Addr M m w G)) ≤ _
  simp only [Events, Tags, Addr, Gates.Addr, Fintype.card_sum, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin]
  have hl : 1 ≤ M+m+w+G+1 := by omega
  nlinarith [Nat.pow_le_pow_left hl 2, Nat.pow_le_pow_left hl 3, Nat.pow_le_pow_left hl 4,
    sq_nonneg (M+m+w+G+1), Nat.mul_le_mul hl hl]

end Image

open LPPCP

/-- **Proofs of proximity for parity images of circuit languages.** There are absolute `t` and
`σ > 0` such that for every circuit `C` with `m ≥ 1` input bits, `w` witness bits and `G` gates
and every system `B` of `M ≥ 1` parity checks on `m` bits, the language
`B(W) = {B z : C accepts z}` has a verifier with seven-bit tests and size `(M+m+w+G+1)^t`,
perfect completeness, and rejection at least `σ δ` for words at relative distance at least `δ`
from `B(W)`. -/
theorem image_pcpp : ∃ (t : ℕ) (σ : ℝ), 0 < σ ∧
    ∀ {M m w G : ℕ}, 0 < M → 0 < m → ∀ (C : Circuit m w G) (B : System m M),
    ∃ (p R : ℕ) (T : Fin R → LocalTest M p 7), 0 < R ∧ p+R ≤ (M+m+w+G+1)^t ∧
      (∀ z u, C.reject z u = false → ∃ π, ∀ i, (T i).reject (eval B z) π = false) ∧
      ∀ z' π (δ : ℝ), δ ≤ 1 → (∀ z u, C.reject z u = false → δ ≤ dist z' (eval B z) / M) →
        σ * δ ≤ localRejection T z' π := by
  obtain ⟨d, Bc, hB, h⟩ := Near.presentation_pcpp
  refine ⟨4*d, 1/(Bc+1), by positivity, ?_⟩
  intro M m w G hM hm C B
  by_cases hn : ∃ z u, C.reject z u = false
  · obtain ⟨z₀, u₀, hu₀⟩ := hn
    obtain ⟨p, R, T, hR, hs, he, hd⟩ := h hM _ _ ⟨_, z₀, u₀, hu₀, rfl⟩ (Image.describes C B hM hm)
    have hsz : (2 * (Image.system C B hM hm).size)^d ≤ (M+m+w+G+1)^(4*d) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Image.size C B hM hm) _
    refine ⟨p, R, T, hR, hs.trans hsz, fun z u hu => he _ ⟨z, u, hu, rfl⟩, ?_⟩
    intro z' π δ _ hδ
    obtain ⟨y, ⟨z, u, hu, rfl⟩, hy⟩ := hd z' π
    have ht : 0 ≤ localRejection T z' π :=
      div_nonneg (Finset.sum_nonneg fun _ _ => val_nn _) (by positivity)
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < Bc+1)]
    linarith only [ht, hy, hδ z u hu]
  · let T : Fin 1 → LocalTest M 0 7 := fun _ => ⟨fun _ => .inl ⟨0, hM⟩, fun _ => false⟩
    refine ⟨0, 1, T, by decide, Nat.succ_le_of_lt (by positivity),
      fun z u hu => (hn ⟨z, u, hu⟩).elim, ?_⟩
    intro z' π δ hδ _
    have ht : localRejection T z' π = 1 := by simp [T, localRejection, LocalTest.reject, LPPCP.val]
    rw [ht, one_div, inv_mul_le_iff₀ (by positivity : 0 < Bc+1)]; linarith

end Paper

end Lemmata.BoundedIndependence
