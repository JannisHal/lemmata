module

public import Lemmata.PerfectComm.Separator.Small

/-! Greedy covering of the disjoint pairs, including empty shores. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V : Type} {G : SimpleGraph V} [Finite V]

def code (p : Input G) (v : V) : Fin 3 := if v ∈ p.K then 0 else if v ∈ p.S then 1 else 2

omit [Finite V] in
lemma code_inj : Function.Injective (code (G:=G)) := by
  intro p q eq
  have K : p.K = q.K := by
    ext v
    have e := congrFun eq v
    unfold code at e
    split_ifs at e <;> simp_all
  have S : p.S = q.S := by
    ext v
    by_cases h : v ∈ p.K
    · have hq : v ∈ q.K := K ▸ h
      exact iff_of_false (p.disj h) (q.disj hq)
    have e := congrFun eq v
    simp only [code,← K,h,ite_false] at e
    split_ifs at e <;> simp_all
  cases p; cases q; congr

instance : Finite (Input G) := Finite.of_injective _ code_inj

namespace Fast

lemma step (ext : ExtensionPrinciple) (perf : Perfect G) (hn : 2 ≤ Nat.card V)
    {D : Set (Input G)} (ne : D.Nonempty) : ∃ C : Set V, ∃ E ⊆ D,
      (E.ncard:ℝ) ≤ D.ncard * Real.exp (-eta (Nat.card V)) ∧ ∀ p ∈ D, p ∉ E → Sep p C := by
  let _ := Fintype.ofFinite D
  have pos : 0 < (D.ncard:ℝ) := Nat.cast_pos.mpr (Set.ncard_pos D.toFinite |>.mpr ne)
  let μ : Law D := ⟨fun _ => (D.ncard:ℝ)⁻¹,fun _ => by positivity,by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,mul_inv_cancel₀ pos.ne']⟩
  obtain ⟨C,h⟩ := mass ext perf hn μ Subtype.val
  let T := {p : D | Sep p.val C}
  let H := Subtype.val '' T
  have sub : H ⊆ D := fun _ ⟨p,_,e⟩ => e ▸ p.property
  have eq : μ.pr T = (H.ncard:ℝ) * (D.ncard:ℝ)⁻¹ := by
    unfold H Law.pr
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,← Law.card_sum,Finset.sum_mul]
    simp [μ,ite_mul]
  change eta _ < μ.pr T at h
  rw [eq,← div_eq_mul_inv,lt_div_iff₀ pos] at h
  refine ⟨C,D \ H,Set.sdiff_subset,?_,?_⟩
  · have e : ((D \ H).ncard:ℝ) + H.ncard = D.ncard := by
      exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset sub
    nlinarith [mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (eta (Nat.card V))) pos.le]
  · intro p hp rem
    have ph : p ∈ H := by_contra (fun out => rem ⟨hp,out⟩)
    obtain ⟨a,ha,e⟩ := ph
    exact e ▸ (show Sep a.val C from ha)

lemma greedy (ext : ExtensionPrinciple) (perf : Perfect G) (hn : 2 ≤ Nat.card V)
    (t : ℕ) (D : Set (Input G)) :
    ∃ F : Set (Set V), ∃ R ⊆ D, F.ncard ≤ t ∧
      (R.ncard:ℝ) ≤ D.ncard * Real.exp (-eta (Nat.card V)) ^ t ∧
      ∀ p ∈ D, p ∉ R → ∃ C ∈ F, Sep p C := by
  induction t generalizing D with
  | zero => exact ⟨∅,D,Set.Subset.rfl,by simp,by simp,fun _ hp h => (h hp).elim⟩
  | succ t ih =>
    rcases D.eq_empty_or_nonempty with h|hd
    · subst D; exact ⟨∅,∅,by simp⟩
    obtain ⟨C,E,sub,shrink,cov⟩ := step ext perf hn hd
    obtain ⟨F,R,rd,bd,sz,cover⟩ := ih E
    refine ⟨insert C F,R,rd.trans sub,(Set.ncard_insert_le _ _).trans (Nat.succ_le_succ bd),?_,?_⟩
    · rw [pow_succ',← mul_assoc]
      exact sz.trans (mul_le_mul_of_nonneg_right shrink (by positivity))
    · intro p hp rem
      by_cases h : p ∈ E
      · obtain ⟨A,ha,pa⟩ := cover p h rem
        exact ⟨A,Set.mem_insert_of_mem _ ha,pa⟩
      exact ⟨C,Set.mem_insert _ _,cov p hp h⟩

lemma vanishes {n : ℕ} (hn : 2 ≤ n) :
    (3:ℝ)^n * Real.exp (-eta n) ^ (n^13) < 1 := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have big : (3:ℝ) < Real.exp (9/8) := by
    rw [show (9:ℝ)/8 = 1+1/8 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9,Real.add_one_le_exp (1/8)]
  have eq : ((n^13:ℕ):ℝ)* -eta n = -((n:ℝ)*(9/8)) := by
    unfold eta; push_cast; field_simp
  rw [← Real.exp_nat_mul,eq,Real.exp_neg]
  rw [← div_eq_mul_inv,div_lt_one (Real.exp_pos _),Real.exp_nat_mul]
  exact pow_lt_pow_left₀ big (by norm_num) (by omega)

theorem separator (ext : ExtensionPrinciple) (perf : Perfect G) (hn : 2 ≤ Nat.card V) :
    ∃ F, F.ncard ≤ Nat.card V ^ 13 ∧ SeparatorOf G F := by
  have size := Nat.card_le_card_of_injective _ (code_inj (G:=G))
  rw [Nat.card_fun,Nat.card_fin] at size
  obtain ⟨F,R,_,bd,sz,cov⟩ := greedy ext perf hn (Nat.card V ^ 13) Set.univ
  rw [Set.ncard_univ] at sz
  have le : (Nat.card (Input G):ℝ) ≤ (3:ℝ)^(Nat.card V) := by exact_mod_cast size
  have small : (R.ncard:ℝ) < 1 := (sz.trans (mul_le_mul_of_nonneg_right le (by positivity))).trans_lt (vanishes hn)
  have eq := (Set.ncard_eq_zero R.toFinite).mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (show R.ncard < 1 by exact_mod_cast small)))
  exact ⟨F,bd,fun p => cov p (Set.mem_univ _) (by simp [eq])⟩

end Fast
end Lemmata.PerfectComm.Separator
