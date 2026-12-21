module

public import Lemmata.RLModelMismatch.Proof.GeometricEpisode
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch.ExactTrace
open Lemmata.RL Function Filter
open scoped Topology
noncomputable section

abbrev Table := StateValues (Fin 3)

def point (i : Fin 3) : Table := fun j => if i = j then 1 else 0

lemma dot (i : Fin 3) (x : Table) : rowDot (point i) x = x i := by simp [rowDot,point]

lemma prob (i : Fin 3) : IsProbabilityRow (point i) := by
  constructor
  · intro j; unfold point; split <;> norm_num
  · simp [point]

/-- The simulator cycles deterministically through all three states. -/
def model : Simulator (Fin 3) Unit where
  discount := 90/91
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => point 0 i.1
  nominal := fun i => point (i.1+1)
  nominal_prob := fun i => prob (i.1+1)

def π : Fin 3 → Unit := fun _ => ()

/-- The translated set is the whole segment from the nominal row to a jump to zero. -/
def U (i : Fin 3) : RowSet (Fin 3) where
  carrier := (fun z : ℝ => z • (point 0 - point (i+1))) '' Set.Icc 0 1
  nonempty := ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩
  compact := isCompact_Icc.image (by fun_prop)

def C : Uncertainty model where
  trueOffsets := fun i => U i.1
  proxyOffsets := fun i => U i.1
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    rintro ⟨i,a⟩ _ ⟨z,⟨hl,hu⟩,rfl⟩
    change IsProbabilityRow (point (i+1) + z • (point 0 - point (i+1)))
    constructor
    · intro j
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      linarith only [mul_nonneg hl ((prob 0).1 j),mul_nonneg (sub_nonneg.mpr hu) ((prob (i+1)).1 j)]
    · simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,Finset.sum_sub_distrib,(prob _).2,sub_self,mul_zero,add_zero]

def r : ℝ := 273/275

def d : ℝ := 54/55

def path : ℕ → Fin 3
  | 0 => 0
  | t+1 => path t + 1

def R : Rollout model π Unit where
  p := fun _ => 1
  prob := ⟨fun _ => zero_le_one,by simp⟩
  state := fun t _ => path t
  cap := 3
  stop := fun _ => 3
  bounded := fun _ => le_rfl
  stopping := fun _ _ _ _ => Iff.rfl
  transition := by
    intro t _ w _ f
    simp only [path,model,Simulator.nominal,dot]

def trace (restart : Bool) := R.geometric restart (by norm_num [r] : 0 ≤ r)

lemma support (x : Table) (i : Fin 3) :
    (U i).support x = max 0 (x 0-x (i+1)) := by
  have he (z : ℝ) : rowDot (z • (point 0 - point (i+1))) x = z * (x 0-x (i+1)) := by
    rw [← dot 0 x,← dot (i+1) x,← rowDot_sub_left]
    simp [rowDot,mul_assoc,Finset.mul_sum]
  apply le_antisymm
  · apply RowSet.support_le
    rintro _ ⟨z,⟨hl,hu⟩,rfl⟩
    rw [he]
    rcases le_total (x 0-x (i+1)) 0 with hn|hn
    · exact (mul_nonpos_of_nonneg_of_nonpos hl hn).trans (le_max_left ..)
    · exact (mul_le_of_le_one_left hn hu).trans (le_max_right ..)
  · have h (z) (hz : z ∈ Set.Icc (0:ℝ) 1) := (U i).dot_le_support x
      (p := z • (point 0 - point (i+1))) ⟨z,hz,rfl⟩
    apply max_le
    · simpa only [he,zero_mul] using h 0 ⟨le_rfl,zero_le_one⟩
    · simpa only [he,one_mul] using h 1 ⟨zero_le_one,le_rfl⟩

def v : Table := fun i => if i = 0 then 91 else 90

def δ (x : Table) (i : Fin 3) := point 0 i + 90/91 * max (x 0) (x (i+1)) - x i

lemma bellman (x : Table) (i : Fin 3) : model.bellmanPolicy C.trueOffsets π x i = x i + δ x i := by
  rw [Simulator.bellmanPolicy,Simulator.bellmanRows_apply]
  change point 0 i + 90/91 * (rowDot (point (i+1)) x + (U i).support x) = _
  rw [dot,support,δ]
  rcases le_total (x 0) (x (i+1)) with h|h
  · rw [max_eq_right h,max_eq_left (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,max_eq_right (sub_nonneg.mpr h)]; ring

theorem data : C.beta = 0 ∧ C.policyValue π = v ∧ R.covers ∧
    0 < r ∧ r < 1 ∧ model.discount*r = d ∧ (∀ ρ : ℝ, model.discount*(1+ρ*C.beta) < 1) ∧
    ¬ ∃ L, C.Overlap π r L ∧ model.discount*(L+r) < 1 := by
  have hb : C.beta = 0 := (C.beta_zero_iff).mpr (fun _ => rfl)
  refine ⟨hb,?_,?_,by norm_num [r],by norm_num [r],by norm_num [model,r,d],
    fun ρ => by rw [hb]; norm_num [model],?_⟩
  · symm; apply (C.true_policy_contracting π).fixedPoint_unique
    funext i; rw [bellman]; fin_cases i <;> norm_num [δ,v,point]
  · intro i
    refine ⟨(),zero_lt_one,i.val,i.isLt,?_⟩
    fin_cases i <;> rfl
  · rintro ⟨L,ho,hk⟩
    have he := ho 0 (1 • (point 0 - point (0+1))) ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
    norm_num [model,rowL1,Fin.sum_univ_three,point,r] at he hk
    linarith

def g (x : Table) (i : Fin 3) :=
  if i = 0 then δ x 0 + d * (δ x 1 + d * δ x 2)
  else if i = 1 then δ x 1 + d * δ x 2 else δ x 2

/-- The geometric rules coincide: all three pre-stop states are distinct. -/
theorem increment (restart : Bool) (x : Table) (i : Fin 3) :
    (trace restart).increment C x i () = g x i := by
  have he (t : ℕ) : (trace restart).error C x t () = δ x (path t) := by
    change Exploration.tdError C π x (path t,path t+1) = _
    have hb := bellman x (path t)
    rw [Simulator.bellmanPolicy,Simulator.bellmanRows_apply] at hb
    simp only [model,Simulator.nominal,dot,C,Exploration.tdError] at hb ⊢
    linarith only [hb]
  simp only [Episode.increment,he]
  cases restart <;> fin_cases i <;>
    norm_num [g,d,trace,Episode.z,Rollout.geometric,Rollout.historyWeight,Rollout.addVisit,
      R,model,r,path,Finset.sum_range_succ] <;> ring

end
end Lemmata.RLModelMismatch.ExactTrace
