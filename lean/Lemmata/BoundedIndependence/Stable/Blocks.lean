module

public import Lemmata.BoundedIndependence.FixedHost.Local.Exponential
public import Lemmata.BoundedIndependence.FixedHost.Rank.Regular
public import Lemmata.ExtendedFormulations.Main
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A fixed family of block tests. The shift is chosen only after the scopes.
Counting cylinders instead of a Chernoff bound keeps the proof discrete. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
namespace Stable
variable {I B V : Type} [Fintype I] [Fintype B] [Fintype V]
  [DecidableEq I] [DecidableEq B] [DecidableEq V] {k d : ℕ}

def tests (e : B × Fin k ≃ I) (j : B) : Finset I := univ.image fun r => e (j,r)

def agree (e : B × Fin k ≃ I) (u v : Cube I) : Finset B :=
  univ.filter fun j => ∀ i ∈ tests e j, u i = v i

omit [Fintype I] [Fintype B] [DecidableEq B] in
lemma count_tests (e : B × Fin k ≃ I) (j : B) : (tests e j).card = k := by
  rw [tests,card_image_of_injective _ (fun a b h => (Prod.mk.inj (e.injective h)).2)]
  simp

omit [Fintype I] [Fintype B] [DecidableEq B] in
lemma owner (e : B × Fin k ≃ I) {j : B} {i : I} (hi : i ∈ tests e j) :
    (e.symm i).1 = j := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  simp

def cylinder (e : B × Fin k ≃ I) (z : Cube I) (T : Finset B) : Finset (Cube I) :=
  Fintype.piFinset fun i => if i ∈ T.biUnion (tests e) then {z i} else univ

omit [Fintype B] [DecidableEq B] in
lemma cylinder_count (e : B × Fin k ≃ I) (z : Cube I) (T : Finset B) :
    (cylinder e z T).card * 2^(T.card*k) = 2^Fintype.card I := by
  let U := T.biUnion (tests e)
  have he : U.card = T.card*k := by
    unfold U
    rw [card_biUnion]
    · simp [count_tests]
    · intro a _ b _ hab
      exact disjoint_left.mpr fun _ ha hb => hab ((owner e ha).symm.trans (owner e hb))
  have ht (i : I) : (if i ∈ U then ({z i} : Finset Bool) else univ).card =
      if i ∈ U then 1 else 2 := by split <;> simp
  rw [cylinder,Fintype.card_piFinset]
  simp only [← show U = T.biUnion (tests e) from rfl,ht,prod_ite,prod_const_one,one_mul,prod_const]
  rw [← pow_add,← he,filter_not,filter_mem_eq_inter,univ_inter,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

omit [DecidableEq V] [DecidableEq B] in
lemma far (e : B × Fin k ≃ I) (f : Cube V → Cube I) (r : ℕ)
    (h : Fintype.card V + Fintype.card B < r*k) :
    ∃ u, ∀ y, (agree e u (f y)).card < r := by
  let bad := univ.biUnion fun y => (univ.powersetCard r).biUnion (cylinder e (f y))
  have hs : bad.card * 2^(r*k) ≤ (2^Fintype.card V) * (2^Fintype.card B * 2^Fintype.card I) := by
    have hb : (univ.powersetCard r : Finset (Finset B)).card ≤ 2^Fintype.card B := by
      rw [card_powersetCard,card_univ]; exact Nat.choose_le_two_pow _ _
    rw [← show (univ : Finset (Cube V)).card = 2^Fintype.card V by simp [Cube]]
    apply Packing.union_bound
    intro y _
    apply le_trans _ (Nat.mul_le_mul_right _ hb)
    apply Packing.union_bound
    intro T hT
    rw [← (mem_powersetCard.mp hT).2, cylinder_count]
  have hl : bad.card < (univ : Finset (Cube I)).card := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^(r*k))
    refine hs.trans_lt ?_
    rw [← mul_assoc,← pow_add,mul_comm _ (2^Fintype.card I)]
    simp only [card_univ,Cube,Fintype.card_fun,Fintype.card_bool]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h) (by positivity)
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hl
  refine ⟨u,fun y => lt_of_not_ge fun hy => hu ?_⟩
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hy
  refine mem_biUnion.mpr ⟨y,mem_univ _,mem_biUnion.mpr ⟨T,mem_powersetCard.mpr
    ⟨subset_univ _,he⟩,Fintype.mem_piFinset.mpr fun i => ?_⟩⟩
  split
  · rename_i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    exact mem_singleton.mpr ((mem_filter.mp (ht hj)).2 i hij)
  · exact mem_univ _

omit [Fintype V] [DecidableEq V] [DecidableEq B] in
lemma agree_translate (e : B × Fin k ≃ I) (S : I → Finset V) (u : Cube I) (x y : Cube V) :
    agree e (translate S u x) (evaluate S y) = agree e u (evaluate S (fun v => x v ^^ y v)) := by
  ext j
  rw [agree,agree,mem_filter,mem_filter]
  simp only [mem_univ,true_and,evaluate,Rank.translate,sum_xor]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  cases u i <;> cases parity (S i) x <;> cases parity (S i) y <;> decide

/-- The extension is an average of local *failure* indicators minus one half. -/
def slack (e : B × Fin k ≃ I) (y z : Cube I) : ℝ :=
  1/2 - (Fintype.card B : ℝ)⁻¹ * (agree e z y).card

omit [DecidableEq B] in
lemma budget [Nonempty B] (e : B × Fin k ≃ I) (y : Cube I) : Local.Budget k 1 (slack e y) := by
  let f (j : B) (z : Cube I) : ℝ := if ∀ i ∈ tests e j, z i = y i then 0 else 1
  have h (j : B) (_ : j ∈ univ) : Local.Budget k 1 (f j) := by
    apply Local.Budget.one (U := tests e j) _ (count_tests e j).le zero_le_one
    · intro x z; unfold f; split <;> split <;> norm_num
    · intro x z h
      unfold f
      have he : (∀ i ∈ tests e j, x i = y i) ↔ (∀ i ∈ tests e j, z i = y i) :=
        forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
      simp only [he]
  have H := (Local.Budget.add univ f (fun _ => 1) h).unit
    (b := 1/2) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card B)))
  have hp : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have eq : (fun x => (Fintype.card B : ℝ)⁻¹ * (∑ j, f j x) - 1/2) = slack e y := by
    funext x
    have hs : ∑ j, f j x = (Fintype.card B : ℝ) - (agree e x y).card := by
      rw [eq_sub_iff_add_eq,agree,← sum_boole,← sum_add_distrib]
      have hn (j : B) : f j x + (if ∀ i ∈ tests e j, x i = y i then 1 else 0) = 1 := by
        unfold f; split <;> norm_num
      simp only [hn,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [hs,mul_sub,inv_mul_cancel₀ hp,slack]; ring
  rwa [eq,sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp] at H

omit [DecidableEq B] in
theorem rank [Nonempty B] (e : B × Fin k ≃ I) (S : I → Finset V) (u : Cube I)
    (hi : IndependentTo S (2*d)) {a δ : ℝ} (ha : 0 < a) (hk : k ≤ d)
    (hg : 0 + k*a + δ ≤ (1/2:ℝ)) {c : ℝ}
    (get : ∀ r : ℕ, δ*Real.exp (speed a*d) ≤ 54*(r+1:ℝ)^2 → c ≤ r) :
    (⌈c⌉₊ : ℕ∞) ≤ sdpRank (fun x y => slack e (evaluate S y) (translate S u x)) := by
  have w := Local.witness_of_budget (δ := δ) (φ := translate S u) (ψ := evaluate S)
    (fun y => slack e (evaluate S y)) (fun _ => budget e _) hk ha.le (c := -(1/2))
    (fun x y => by unfold slack; linarith [show 0 ≤ (Fintype.card B : ℝ)⁻¹ *
      (agree e (translate S u x) (evaluate S y)).card by positivity])
    (expect_le univ_nonempty fun y _ => by
      have he : agree e (evaluate S y) (evaluate S y) = univ := by simp [agree]
      rw [slack,he,card_univ,inv_mul_cancel₀ (by positivity)]; norm_num) (by linarith)
  apply enat_le_of_forall_nat
  intro r hr
  have hp := (sdpRank_bounds _).2.trans (add_le_add_left hr 1)
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at hp
  obtain ⟨A,C,hA,hC,hAC⟩ := psdRank_le_iff.mp hp
  refine ENat.natCast_le_natCast.mpr (Nat.ceil_le.mpr (get r ?_))
  have h := w.semidefinite (translate_uniform hi u) (evaluate_uniform hi) le_rfl ha
    (R := Fin (r+1)) ⟨A,C,hA,hC,fun x y => (hAC x y).trans (PSD.pair_trace _ (hC y).isHermitian).symm⟩
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h
end Stable
