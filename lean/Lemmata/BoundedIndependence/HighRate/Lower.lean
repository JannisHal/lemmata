module

public import Lemmata.BoundedIndependence.HighRate.Grid
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.MinimumBound
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Lower bounds for the matroids of Appendix D. The normalized slack of the basis of a shifted
codeword at the center of a codeword is the average inner distance of the two words, minus a
margin. Each outer position contributes a term that reads only the `h` bits of its symbol, so
the separating functional applies directly to the bit serializations, which are uniform on any
`k` coordinates by interpolation. This is the direct alternative to the change of alphabet in the
paper, available because `h ≤ k/2`. -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.Local
open scoped Classical
open Real (exp)
set_option linter.unusedSectionVars false
namespace HighRate
variable {F E P R : Type} [_root_.Field F] [Fintype F] [DecidableEq E] [Fintype E]
  [AddCommGroup P] [Module ℝ P] {K L Q h : ℕ}

section Gap
variable (U : F → (Fin L → Fin Q)) (σ : Cube (Fin h) ≃ F)

/-- Disagreements of the inner words in outer position `i`. -/
def apart (yb z : Cube (Bits K h)) (i : Fin K) : ℝ :=
  (L : ℝ) - agree (U (symbol σ z i)) (U (symbol σ yb i))

/-- The test column: average inner distance minus the margin `β`. -/
def igap (β : ℝ) (yb z : Cube (Bits K h)) : ℝ :=
  ((K * L : ℕ) : ℝ)⁻¹ * ∑ i, apart U σ yb z i - β

lemma agree_le (u z : Fin L → Fin Q) : agree u z ≤ L := by
  unfold agree; exact (card_le_univ _).trans (by simp)

lemma apart_nn (yb z : Cube (Bits K h)) (i : Fin K) : 0 ≤ apart U σ yb z i := by
  unfold apart
  have := agree_le (U (symbol σ z i)) (U (symbol σ yb i))
  have : ((agree (U (symbol σ z i)) (U (symbol σ yb i)) : ℕ) : ℝ) ≤ L := by exact_mod_cast this
  linarith

lemma apart_le (yb z : Cube (Bits K h)) (i : Fin K) : apart U σ yb z i ≤ L := by
  unfold apart; have : (0:ℝ) ≤ agree (U (symbol σ z i)) (U (symbol σ yb i)) := by positivity
  linarith

lemma apart_self (yb : Cube (Bits K h)) (i : Fin K) : apart U σ yb yb i = 0 := by
  unfold apart agree
  simp

/-- Each term reads the `h` bits of one symbol. -/
lemma apart_budget (yb : Cube (Bits K h)) (i : Fin K) : Budget h L (apart U σ yb · i) := by
  let S : Finset (Bits K h) := {i} ×ˢ univ
  have hr : Reads S (fun z => apart U σ yb z i) := by
    intro x z he
    have hh : block x i = block z i := funext fun r => he (i,r) (by simp [S])
    simp only [apart, symbol, hh]
  refine Budget.one hr (by simp [S]) (Nat.cast_nonneg L) ?_
  intro x z
  linarith [apart_le U σ yb z i, apart_nn U σ yb x i]

theorem igap_budget (hm : 0 < K * L) (β : ℝ) (yb : Cube (Bits K h)) :
    Budget h 1 (igap U σ β yb) := by
  have ht := Budget.add univ (fun i z => apart U σ yb z i) (fun _ => (L:ℝ))
    (fun i _ => apart_budget U σ yb i)
  have he := ht.unit (a := ((K * L : ℕ) : ℝ)⁻¹) (b := β) (by positivity)
  have hw : ((K * L : ℕ) : ℝ)⁻¹ * ∑ _i : Fin K, (L:ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp : (0:ℝ) < (K * L : ℕ) := by exact_mod_cast hm
    push_cast at hp ⊢
    exact inv_mul_cancel₀ hp.ne'
  rw [hw] at he
  exact he

lemma igap_self (β : ℝ) (yb : Cube (Bits K h)) : igap U σ β yb yb = -β := by
  simp [igap, apart_self]

lemma igap_le (hm : 0 < K * L) {β : ℝ} (hb : 0 ≤ β) (yb z : Cube (Bits K h)) :
    igap U σ β yb z ≤ 1 := by
  unfold igap
  have hs : ∑ i, apart U σ yb z i ≤ (K * L : ℕ) := by
    calc ∑ i, apart U σ yb z i ≤ ∑ _i : Fin K, (L : ℝ) := sum_le_sum fun i _ => apart_le U σ yb z i
      _ = (K * L : ℕ) := by simp
  have hp : (0:ℝ) < (K * L : ℕ) := by exact_mod_cast hm
  have : ((K * L : ℕ) : ℝ)⁻¹ * ∑ i, apart U σ yb z i ≤ 1 := by
    rw [inv_mul_le_iff₀ hp]; linarith
  linarith

/-- The slack identity: the test column is one minus the margin minus the normalized number of
common grid elements. -/
lemma igap_eq (e : Fin K × Fin L × Fin Q ↪ E) (hm : 0 < K * L) (β : ℝ) (yb z : Cube (Bits K h)) :
    igap U σ β yb z = 1 - β - ((K * L : ℕ) : ℝ)⁻¹ * (crow e U σ z ∩ crow e U σ yb).card := by
  rw [crow_inter, igap]
  simp only [apart, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hK : (K:ℝ) ≠ 0 := by have : 0 < K := Nat.pos_of_mul_pos_right hm; positivity
  have hL : (L:ℝ) ≠ 0 := by have : 0 < L := Nat.pos_of_mul_pos_left hm; positivity
  field_simp
  ring

end Gap

section Test
variable {U : F → (Fin L → Fin Q)} {σ : Cube (Fin h) ≃ F} {X Y : Type} [Fintype Y] [Nonempty Y]
  {φ : X → Cube (Bits K h)} {ψ : Y → Cube (Bits K h)} {d : ℕ} {u δ β : ℝ}

/-- The separating functional sees the test columns. -/
theorem test_witness (hm : 0 < K * L) (hb : 0 ≤ β) (hu : 0 < u) (hd : h ≤ d)
    (hg : 0 + h*u + δ ≤ β) :
    Witness φ ψ (fun x y => igap U σ β (ψ y) (φ x)) d u δ := by
  refine witness_of_budget (fun y => igap U σ β (ψ y)) (fun y => igap_budget U σ hm β _)
    hd hu.le (c := -β) (fun x y => igap_le U σ hm hb _ _) ?_ ?_
  · apply expect_le univ_nonempty
    intro y _
    rw [igap_self U σ]
  · linarith
end Test

section Bounds
variable (v : Fin K ≃ F) {k d : ℕ} {e : Fin K × Fin L × Fin Q ↪ E}
  {U : F → (Fin L → Fin Q)} {σ : Cube (Fin h) ≃ F} (hA : Admissible K h k d U)
  {α β : ℝ}

/-- Row words: serialized codewords. -/
def rowWord (x : rs v k) : Cube (Bits K h) := translated σ (rs v k) 0 x
/-- Column words: serialized shifted codewords. -/
def colWord (y : rs v k) : Cube (Bits K h) := translated σ (rs v k) (shift v k) y

lemma rowWord_eq (x : rs v k) : rowWord (σ := σ) v x = asWord σ x.val := by
  simp [rowWord, translated]
lemma colWord_eq (y : rs v k) : colWord (σ := σ) v y = asWord σ (y.val + shift v k) := rfl

/-- The test matrix of the matroid. -/
def slack (β : ℝ) (x y : rs v k) : ℝ := igap U σ β (colWord (σ := σ) v y) (rowWord (σ := σ) v x)

lemma uniform_mono {X I : Type} [Fintype X] {φ : X → Cube I} {t t' : ℕ} (h : UniformTo φ t)
    (ht : t' ≤ t) : UniformTo φ t' := fun s hn hs => h s hn (hs.trans ht)

lemma row_uniform {t : ℕ} (ht : t ≤ k) : UniformTo (rowWord (σ := σ) v (k := k)) t :=
  uniform_mono ((projects v).uniform σ 0) ht
lemma col_uniform {t : ℕ} (ht : t ≤ k) : UniformTo (colWord (σ := σ) v (k := k)) t :=
  uniform_mono ((projects v).uniform σ (shift v k)) ht

variable {v}

lemma price_column (hm : 0 < K * L) {ok : P → Prop}
    (D : Model (matroid v (e := e) (σ := σ) hA) ok α) (x y : rs v k) :
    (normalize (K * L) β (D.price (center v (e := e) (U := U) (σ := σ) x))).atPt
      (D.point (column v (e := e) (U := U) (σ := σ) y)) = slack v (k := k) (U := U) (σ := σ) β x y := by
  rw [eval, D.exact_on _ _ (column_isBase v hA y), slack, igap_eq U σ e hm, rowWord_eq,
    colWord_eq, center, column, inter_comm]

lemma price_valid (hm : 0 < K * L) {ok : P → Prop}
    (D : Model (matroid v (e := e) (σ := σ) hA) ok α) (hα : 0 ≤ α)
    (hc : α * ((K * L - d : ℕ) : ℝ) ≤ (1 - β) * (K * L : ℕ)) (x : rs v k) (p : P) (hp : ok p) :
    0 ≤ (normalize (K * L) β (D.price (center v (e := e) (U := U) (σ := σ) x))).atPt p := by
  obtain ⟨B, hB, hv⟩ := D.guarantee (center v (e := e) (U := U) (σ := σ) x) p hp
  have hh := ((isBase v hA B).mp hB).2 x
  rw [inter_comm] at hh
  have hm' : (0:ℝ) < (K * L : ℕ) := by exact_mod_cast hm
  rw [eval, sub_nonneg, inv_mul_le_iff₀ hm', mul_comm ((K * L : ℕ) : ℝ)]
  exact hv.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hα).trans hc)

/-- From a maximization formulation to a test of the matrix. -/
def maxLinear (hm : 0 < K * L) (hα : 0 ≤ α)
    (hc : α * ((K * L - d : ℕ) : ℝ) ≤ (1 - β) * (K * L : ℕ))
    (D : BaseLP (matroid v (e := e) (σ := σ) hA) P R α) :
    AffineLP (slack v (k := k) (U := U) (σ := σ) β) P R where
  H := D.H
  point y := D.data.point (column v (e := e) (U := U) (σ := σ) y)
  objective x := normalize (K * L) β (D.data.price (center v (e := e) (U := U) (σ := σ) x))
  feasible _ := D.data.feasible _ (column_isBase v hA _)
  exact_on := price_column hA hm D.data
  valid := price_valid hA hm D.data hα hc

def maxPSD (hm : 0 < K * L) (hα : 0 ≤ α)
    (hc : α * ((K * L - d : ℕ) : ℝ) ≤ (1 - β) * (K * L : ℕ))
    (D : BaseSDP (matroid v (e := e) (σ := σ) hA) P R α) :
    PSD.AffineSDP (slack v (k := k) (U := U) (σ := σ) β) P R where
  pencil := D.pencil
  point y := D.data.point (column v (e := e) (U := U) (σ := σ) y)
  objective x := normalize (K * L) β (D.data.price (center v (e := e) (U := U) (σ := σ) x))
  feasible _ := D.data.feasible _ (column_isBase v hA _)
  exact_on := price_column hA hm D.data
  valid := price_valid hA hm D.data hα hc

lemma cost_column (hm : 0 < K * L) {ok : P → Prop}
    (D : MinModel (matroid v (e := e) (σ := σ) hA) ok α) (x y : rs v k) :
    (rescale (K * L) β (D.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)).atPt
      (D.point (column v (e := e) (U := U) (σ := σ) y)) = slack v (k := k) (U := U) (σ := σ) β x y := by
  rw [rescale_at, D.exact_on _ _ (column_isBase v hA y), outside_count, slack, igap_eq U σ e hm,
    rowWord_eq, colWord_eq, center, column, crow_card]
  have hm' : (0:ℝ) < (K * L : ℕ) := by exact_mod_cast hm
  rw [inter_comm]
  field_simp
  ring

lemma cost_valid (hm : 0 < K * L) {ok : P → Prop}
    (D : MinModel (matroid v (e := e) (σ := σ) hA) ok α) (hα : 0 < α)
    (hc : α * (β * (K * L : ℕ)) ≤ d) (x : rs v k) (p : P) (hp : ok p) :
    0 ≤ (rescale (K * L) β (D.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)).atPt p := by
  obtain ⟨B, hB, hv⟩ := D.guarantee (center v (e := e) (U := U) (σ := σ) x)ᶜ p hp
  obtain ⟨hcard, hcap⟩ := (isBase v hA B).mp hB
  have hh := hcap x
  rw [outside_count, hcard] at hv
  have hd : (d:ℝ) ≤ (K * L : ℕ) - (B ∩ center v (e := e) (U := U) (σ := σ) x).card := by
    have : (B ∩ center v (e := e) (U := U) (σ := σ) x).card + d ≤ K * L := by
      have := hA.room
      have h2 : (K - k) * (L - h) ≤ K * L := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      omega
    have : ((B ∩ center v (e := e) (U := U) (σ := σ) x).card : ℝ) + d ≤ (K * L : ℕ) := by
      exact_mod_cast this
    linarith
  have hm' : (0:ℝ) < (K * L : ℕ) := by exact_mod_cast hm
  rw [rescale_at, sub_nonneg, le_inv_mul_iff₀ hm', mul_comm]
  apply le_of_mul_le_mul_left _ hα
  exact hc.trans (hd.trans hv)

def minLinear (hm : 0 < K * L) (hα : 0 < α) (hc : α * (β * (K * L : ℕ)) ≤ d)
    (D : MinLP (matroid v (e := e) (σ := σ) hA) P R α) :
    AffineLP (slack v (k := k) (U := U) (σ := σ) β) P R where
  H := D.H
  point y := D.data.point (column v (e := e) (U := U) (σ := σ) y)
  objective x := rescale (K * L) β (D.data.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)
  feasible _ := D.data.feasible _ (column_isBase v hA _)
  exact_on := cost_column hA hm D.data
  valid := cost_valid hA hm D.data hα hc

def minPSD (hm : 0 < K * L) (hα : 0 < α) (hc : α * (β * (K * L : ℕ)) ≤ d)
    (D : MinSDP (matroid v (e := e) (σ := σ) hA) P R α) :
    PSD.AffineSDP (slack v (k := k) (U := U) (σ := σ) β) P R where
  pencil := D.pencil
  point y := D.data.point (column v (e := e) (U := U) (σ := σ) y)
  objective x := rescale (K * L) β (D.data.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)
  feasible _ := D.data.feasible _ (column_isBase v hA _)
  exact_on := cost_column hA hm D.data
  valid := cost_valid hA hm D.data hα hc

variable [Fintype R]

/-- **Finite lower bound, maximization.** -/
theorem max_finite (hm : 0 < K * L) {t : ℕ} (ht : 2 * t ≤ k) (hht : h ≤ t) (hα : 0 ≤ α)
    (hc : α * ((K * L - d : ℕ) : ℝ) ≤ (1 - β) * (K * L : ℕ)) {u δ : ℝ} (hb : 0 ≤ β)
    (hu : 0 < u) (hg : 0 + h*u + δ ≤ β) :
    (BaseLP (matroid v (e := e) (σ := σ) hA) P R α →
      δ * exp (speed u * t) ≤ 54 * (Fintype.card R + 1 : ℝ)^2) ∧
    (BaseSDP (matroid v (e := e) (σ := σ) hA) P R α →
      δ * exp (speed u * t) ≤ 54 * (Fintype.card R + 1 : ℝ)^2) := by
  have hw : Witness (rowWord (σ := σ) v (k := k)) (colWord (σ := σ) v (k := k))
      (slack v (k := k) (U := U) (σ := σ) β) t u δ := test_witness hm hb hu hht hg
  have hφ := row_uniform (σ := σ) v ht
  have hψ := col_uniform (σ := σ) v ht
  have : Nonempty (rs v k) := ⟨0⟩
  constructor
  · intro D
    exact (hw.lp hφ hψ le_rfl hu (maxLinear hA hm hα hc D)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro D
    exact hw.sdp hφ hψ le_rfl hu (maxPSD hA hm hα hc D)

/-- **Finite lower bound, minimum cost with zero-one costs.** -/
theorem min_finite (hm : 0 < K * L) {t : ℕ} (ht : 2 * t ≤ k) (hht : h ≤ t) (hα : 0 < α)
    (hc : α * (β * (K * L : ℕ)) ≤ d) {u δ : ℝ} (hb : 0 ≤ β)
    (hu : 0 < u) (hg : 0 + h*u + δ ≤ β) :
    (MinLP (matroid v (e := e) (σ := σ) hA) P R α →
      δ * exp (speed u * t) ≤ 54 * (Fintype.card R + 1 : ℝ)^2) ∧
    (MinSDP (matroid v (e := e) (σ := σ) hA) P R α →
      δ * exp (speed u * t) ≤ 54 * (Fintype.card R + 1 : ℝ)^2) := by
  have hw : Witness (rowWord (σ := σ) v (k := k)) (colWord (σ := σ) v (k := k))
      (slack v (k := k) (U := U) (σ := σ) β) t u δ := test_witness hm hb hu hht hg
  have hφ := row_uniform (σ := σ) v ht
  have hψ := col_uniform (σ := σ) v ht
  have : Nonempty (rs v k) := ⟨0⟩
  constructor
  · intro D
    exact (hw.lp hφ hψ le_rfl hu (minLinear hA hm hα hc D)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro D
    exact hw.sdp hφ hψ le_rfl hu (minPSD hA hm hα hc D)

end Bounds

end HighRate
