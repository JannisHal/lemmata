module

public import Lemmata.BoundedIndependence.Stable.Subdivision
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Sparse base-four encoding. Singleton digits keep sizes positive even for
padding vertices. Penalizing unused capacity gives valid inequalities on the
whole 0/1 hull, without charging for an extra inequality or for an affine slice. -/
noncomputable section
open Finset Lemmata.ExtendedFormulations
open scoped Classical
namespace Stable
namespace Bag
variable {n : ℕ}

lemma digits (f : Fin n → ℕ) (h : ∀ i, f i < 4)
    (he : ∑ i, f i * 4^i.val = ∑ i : Fin n, 4^i.val) : ∀ i, f i = 1 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have hl : ∑ i : Fin n, f i.succ * 4^i.succ.val = (∑ i, g i * 4^i.val) * 4 := by
      simp only [Fin.val_succ,pow_succ,g,sum_mul,mul_assoc]
    have hr : ∑ i : Fin n, 4^i.succ.val = (∑ i : Fin n, 4^i.val) * 4 := by
      simp only [Fin.val_succ,pow_succ,sum_mul]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i : Fin (n+1) => 4^i.val),hl,hr,
      Fin.val_zero,pow_zero,mul_one] at he
    have h₀ := h 0
    intro i
    refine Fin.cases (by omega) (fun j => ?_) i
    exact ih g (fun j => h j.succ) (by omega) j

variable {N : ℕ} (G : SimpleGraph (Fin N))
abbrev J := Fin N ⊕ Edge G
abbrev Item := Fin N ⊕ J G

def ends : J G → Finset (Fin N)
  | .inl v => {v}
  | .inr e => {e.val.1,e.val.2}

def supp (j : J G) := (ends G j).disjSum {j}

def unitSize (j : J G) : ℕ := 4^((Fintype.equivFin (J G)) j).val
def size (p : Item G) := ∑ j, if p ∈ supp G j then unitSize G j else 0
def cap := ∑ j, unitSize G j

theorem positive (p : Item G) : 0 < size G p := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  have he : ∃ j, p ∈ supp G j := by
    cases p with
    | inl v => exact ⟨.inl v,by simp [supp,ends]⟩
    | inr j => exact ⟨j,by simp [supp]⟩
  obtain ⟨j,hj⟩ := he
  exact ⟨j,mem_univ _,by rw [ite_eq_left hj]; unfold unitSize; positivity⟩

lemma total (T : Finset (Item G)) :
    ∑ p ∈ T, size G p = ∑ j, (T ∩ supp G j).card * unitSize G j := by
  unfold size
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_ite_mem,sum_const,smul_eq_mul]

lemma face (T : Finset (Item G)) : ∑ p ∈ T, size G p = cap G ↔
    ∀ j, (T ∩ supp G j).card = 1 := by
  rw [total,cap]
  constructor
  · intro he
    let e := Fintype.equivFin (J G)
    let f (i) := (T ∩ supp G (e.symm i)).card
    have hf (i) : f i < 4 := by
      apply lt_of_le_of_lt (card_le_card inter_subset_right)
      rw [supp,card_disjSum,card_singleton]
      generalize e.symm i = j
      cases j with
      | inl v => simp [ends]
      | inr a =>
        have := card_insert_le a.val.1 ({a.val.2} : Finset (Fin N))
        rw [card_singleton] at this
        simp only [ends]; omega
    have eq : ∑ i, f i * 4^i.val = ∑ i : Fin (Fintype.card (J G)), 4^i.val := by
      rw [← e.sum_comp (fun i => f i * 4^i.val),← e.sum_comp (fun i => 4^i.val)]
      simpa only [f,e,unitSize,Equiv.symm_apply_apply] using he
    intro j
    simpa only [f,Equiv.symm_apply_apply] using digits f hf eq (e j)
  · intro h; simp [h]

lemma stable (T : Finset (Item G)) (h : ∑ p ∈ T, size G p = cap G) :
    IsIndependentSet G T.toLeft := by
  apply of_edges
  intro e ha hb
  have he := (face G T).mp h (.inr e)
  have eq := card_le_one.mp he.le (.inl e.val.1) (mem_inter.mpr ⟨mem_toLeft.mp ha,
    inl_mem_disjSum.mpr (by simp [ends])⟩) (.inl e.val.2) (mem_inter.mpr ⟨mem_toLeft.mp hb,
    inl_mem_disjSum.mpr (by simp [ends])⟩)
  exact (edge_adj G e).ne (Sum.inl.inj eq)

def fill (s : Sol G) := s.val.disjSum (univ.filter fun j => s.val ∩ ends G j = ∅)

theorem filled (s : Sol G) : ∑ p ∈ fill G s, size G p = cap G := by
  apply (face G _).mpr
  intro j
  have hl : (s.val ∩ ends G j).card ≤ 1 := by
    cases j with
    | inl v => exact (card_le_card inter_subset_right).trans (by simp [ends])
    | inr e =>
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      simp only [ends,mem_insert,mem_singleton] at hx' hy'
      rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
      · rfl
      · exact (s.property _ hx _ hy (edge_adj G e)).elim
      · exact (s.property _ hy _ hx (edge_adj G e)).elim
      · rfl
  have he : fill G s ∩ supp G j = (s.val ∩ ends G j).disjSum
      (if s.val ∩ ends G j = ∅ then {j} else ∅) := by
    ext x; cases x with
    | inl v => simp [supp,fill]
    | inr v => by_cases hv : v = j <;> split <;> simp_all only [supp,fill,inr_mem_disjSum,
        mem_inter,mem_filter,mem_univ,true_and,mem_singleton,notMem_empty,and_false,and_true,iff_self]
  rw [he,card_disjSum]
  split
  · rename_i h; simp [h]
  · rename_i h; have := card_pos.mpr (nonempty_iff_ne_empty.mpr h); rw [card_empty]; omega
end Bag

variable {I : Type} [DecidableEq I]
def incidence (T : Finset I) (i : I) : ℝ := if i ∈ T then 1 else 0

def knapsack (w : I → ℕ) (b : ℕ) := convexHull ℝ
  {x : I → ℝ | ∃ T : Finset I, (∑ i ∈ T, w i) ≤ b ∧ x = incidence T}

namespace Bag
variable {N : ℕ} (G : SimpleGraph (Fin N))

def capacityMap : (Item G → ℝ) →ₗ[ℝ] ℝ :=
  ∑ p, (size G p : ℝ) • (LinearMap.proj p : (Item G → ℝ) →ₗ[ℝ] ℝ)

def profit (W : Finset (Fin N)) : (Item G → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v ∈ W, LinearMap.proj (.inl v)

def cert (W : Finset (Fin N)) : (Item G → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (independentSetOpt G W + N * (cap G : ℝ)) -
    (profit G W + (N : ℝ) • capacityMap G).toAffineMap

lemma calc_cert (W : Finset (Fin N)) (T : Finset (Item G)) :
    cert G W (incidence T) = independentSetOpt G W - ((T.toLeft ∩ W).card : ℝ) +
      N * ((cap G : ℝ) - (∑ p ∈ T, size G p : ℕ)) := by
  have h₁ : profit G W (incidence T) = ((T.toLeft ∩ W).card : ℝ) := by
    simp only [profit,LinearMap.sum_apply,LinearMap.proj_apply,incidence,← mem_toLeft,
      sum_boole,filter_mem_eq_inter,inter_comm W]
  have h₂ : capacityMap G (incidence T) = ((∑ p ∈ T, size G p : ℕ) : ℝ) := by
    simp only [capacityMap,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      incidence,smul_eq_mul,mul_ite,mul_one,mul_zero,Nat.cast_sum]
    rw [sum_ite_mem,univ_inter]
  change independentSetOpt G W + N * (cap G : ℝ) -
    (profit G W (incidence T) + N * capacityMap G (incidence T)) = _
  rw [h₁,h₂]; ring

lemma valid (W : Finset (Fin N)) : ∀ z ∈ knapsack (size G) (cap G), 0 ≤ cert G W z := by
  suffices knapsack (size G) (cap G) ⊆ (cert G W) ⁻¹' Set.Ici 0 from fun _ hz => this hz
  refine convexHull_min ?_ (Convex.affine_preimage _ (convex_Ici _))
  rintro _ ⟨T,ht,rfl⟩
  change 0 ≤ cert G W (incidence T)
  rw [calc_cert]
  rcases ht.eq_or_lt with he|hl
  · rw [he,sub_self,mul_zero,add_zero]
    exact sub_nonneg.mpr (le_independentSetOpt G W ⟨T.toLeft,stable G T he⟩)
  · have h₁ : ((T.toLeft ∩ W).card : ℝ) ≤ N := by
      exact_mod_cast (card_le_univ (T.toLeft ∩ W)).trans (Fintype.card_fin N).le
    have h₂ : ((∑ p ∈ T, size G p : ℕ):ℝ) + 1 ≤ cap G := by exact_mod_cast hl
    nlinarith [independentSetOpt_nonneg G W]

theorem transfer : sdpRank (table G 1) ≤ xcPSD (knapsack (size G) (cap G)) := by
  let v (s : Sol G) := incidence (fill G s)
  have hv (s) : v s ∈ knapsack (size G) (cap G) :=
    subset_convexHull ℝ _ ⟨fill G s,(filled G s).le,rfl⟩
  have he : table G 1 = slackMatrix (cert G) v := by
    ext W s
    change 1 * independentSetOpt G W - value G W s = cert G W (incidence (fill G s))
    rw [calc_cert,filled,sub_self,mul_zero,add_zero,one_mul]
    simp [value,fill]
  rw [he]; exact Proof.sdpRank_slackMatrix_le_xcPSD _ _ hv (valid G)
end Bag

/-- Exponential in item count; the leading parameter n can be arbitrarily large. -/
theorem knapsack_exponential : ∃ c : ℝ, 0 < c ∧ ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (w : I → ℕ) (b : ℕ),
      n ≤ Fintype.card I ∧ (∀ i, 0 < w i) ∧
      (⌈Real.exp (c * Fintype.card I)⌉₊ : ℕ∞) ≤ xcPSD (knapsack w b) ∧
      (⌈Real.exp (c * Fintype.card I)⌉₊ : ℕ∞) ≤ xc (knapsack w b) := by
  obtain ⟨D,c,hc,n₀,h⟩ := exponential 1 le_rfl
  refine ⟨c/(2+D),by positivity,n₀,fun n hn => ?_⟩
  obtain ⟨G,hG,hr,_⟩ := h n hn
  let I := Bag.Item G
  have he : Fintype.card I = n+(n+Fintype.card (Edge G)) := by
    simp only [I,Bag.Item,Bag.J,Fintype.card_sum,Fintype.card_fin]
  have hs : (Fintype.card I : ℝ) ≤ (2+D:ℝ)*n := by
    exact_mod_cast (show Fintype.card I ≤ (2+D)*n by rw [he]; nlinarith [sparse G hG])
  have hl : c/(2+D) * Fintype.card I ≤ c*n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hs hc.le]
  have hb := (ENat.natCast_le_natCast.mpr (Nat.ceil_mono (Real.exp_le_exp.mpr hl))).trans
    (hr.trans (Bag.transfer G))
  exact ⟨I,inferInstance,inferInstance,Bag.size G,Bag.cap G,by rw [he]; omega,
    Bag.positive G,hb,hb.trans (Proof.xcPSD_le_xc _)⟩
end Stable
