module

public import Lemmata.PerfectComm.Paper.Det.Sample

@[expose] public section

/-! Transfer the empirical estimate to the actual neighborhood array.
There is just one approximation error at the start and one at the end. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
open Lemmata.PerfectComm (Perfect)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {l s : Logbook α} {U Y : Finset α}
  {a : Plan} {μ ν : α → ℝ} {R : α → Finset ℕ} {h : History α a.cfg.m}

abbrev Final (a : Plan) (G : SimpleGraph α) (Y : Finset α) (l : Logbook α)
    (μ ν : α → ℝ) (R : α → Finset ℕ) :=
  Record a.cfg G Y l μ (Tests.weight ν (base Y)) a.p a.q R (2*a.cfg.m)

lemma charge (v : Valid a (Fintype.card α)) (sample : Sampled a G Y l μ ν R)
    (rec' : Final a G Y l μ ν R U s h) :
    mean ν (phi G Y l a.q h) ≤ (17/16:ℝ) * mean ν (fun x => base Y x * a.q ^ need l x) := by
  let m := a.cfg.m
  let B := blocked G h (2*m)
  let u := Tests.weight ν (base Y)
  have nu : NN u := fun x => mul_nonneg (sample.prob.1 x) (base_unit Y x).1
  obtain ⟨r,pr,tiny,rate⟩ := v.rate
  have loss (i : ℕ) (hi : i < 2*m) :
      (∑ x, if i ∈ R x ∩ B x then MergeCheck.balance u a.q R B i x else 0) ≤
      a.q*r*∑ x, MergeCheck.balance u a.q R B i x := by
    have eq : MergeCheck.balance u a.q R B i = weights G u a.q R h i := snapshot hi.le
    rw [eq]
    have index : (univ.filter fun x => i ∈ R x ∩ B x) =
        Sweep.members R i ∩ shadow (color G (who m i)) univ (entry h i) := by
      ext x
      simp only [Sweep.members,mem_shadow,B,blocked,mem_filter,mem_inter,mem_range,
        hi,mem_univ,true_and]
      rfl
    rw [← sum_filter,index]
    exact (rec'.charge i hi).trans (mul_le_mul_of_nonneg_right rate
      ((weights_nn nu v.pos _ _ _ _).pos univ))
  have small : ((2*m:ℕ):ℝ)*r ≤ 1/17 := by push_cast; exact tiny
  have sg := MergeCheck.sample_charge nu v.pos v.disc sample.valid (B:=B)
    (fun _ => filter_subset ..) pr small loss
  have initial : (∑ x, u x * a.q^(R x).card) = mean ν (fun x => base Y x * a.q^need l x) := by
    apply sum_congr rfl
    intro x _
    by_cases zero : ν x = 0
    · simp [u,Tests.weight,zero]
    · simp only [u,Tests.weight,sample.exactSize x zero,mul_assoc]
  have final : (∑ x, u x * a.q ^ MergeCheck.guaranteed (palette l m) R B x) =
      mean ν (phi G Y l a.q h) := by
    apply sum_congr rfl
    intro x _
    by_cases zero : ν x = 0
    · simp [u,Tests.weight,zero]
    · simp only [u,Tests.weight,MergeCheck.guaranteed,sample.exactSize x zero,
        mul_assoc,phi,guaranteed,left,palette,B,m]
  rwa [← initial,← final]

def error (a : Plan) := 33/4*a.ρ + (2*a.cfg.m:ℝ)*allowance a.cfg a.p

lemma transfer (v : Valid a (Fintype.card α)) (pr : Prob μ)
    (len : ∀ f, slots f l ≤ 2*a.cfg.m)
    (sample : Sampled a G Y l μ ν R) (sub : U ⊆ Y)
    (rec' : Final a G Y l μ ν R U s h) :
    amount μ a.q U (freq s) ≤ 17/16*amount μ a.q Y (need l) + error a := by
  have first := (abs_le.mp (sample.accurate (fun _ => ∅) (by intro j hj; simp [entry,hj]))).2
  rw [start len] at first
  have last := (abs_le.mp (sample.accurate h rec'.names)).1
  have charged := charge v sample rec'
  obtain ⟨E,em,cov⟩ := rec'.cover
  have dom (x) (hx : x ∈ U) (good : x ∉ E) : guaranteed G l h x ≤ freq s x := by
    by_cases pos : 0 < need l x
    · exact min_le_of_right_le (cov x hx (sub hx) pos good)
    · exact min_le_of_left_le (by omega)
  have out := bill_outside pr.1 (t:=fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    v.pos v.disc sub dom
  have begin' : mean μ (fun x => base Y x * a.q^need l x) = amount μ a.q Y (need l) := by
    rw [base,mask_eq]
    simp only [bill,one_mul,amount]
  change bill μ _ _ _ _ ≤ mean μ (phi G Y l a.q h) + _ at out
  simp only [bill,one_mul] at out
  change amount μ a.q U (freq s) ≤ _ at out
  push_cast at em
  unfold error
  linarith only [out,begin',charged,first,last,em]

structure Result (a : Plan) (G : SimpleGraph α) (Y : Finset α) (l : Logbook α)
    (μ : α → ℝ) (U : Finset α) (s : Logbook α) : Prop where
  len : ∀ f, slots f s ≤ a.cfg.m
  log : Logged G μ a.cfg.tol s
  inside : ∀ f T, (f,T) ∈ s → T ⊆ Y
  charge : amount μ a.q U (freq s) ≤ 17/16*amount μ a.q Y (need l) + error a

variable [StabGen.Labels α] [Nonempty α]

def run (a : Plan) (G : SimpleGraph α) (Y : Finset α) (μ : α → ℝ) (l : Logbook α) :=
  let data := prepare a G Y l μ
  (sweep a.cfg G Y Y l μ (Tests.weight data.1 (base Y)) a.q data.2 (2*a.cfg.m)).bind
    fun U r => .done U r.1

theorem run_ok (v : Valid a (Fintype.card α)) (pg : Perfect G) (pr : Prob μ)
    (log : Logged G μ a.p l) (len : ∀ f, slots f l ≤ 2*a.cfg.m) (Y : Finset α) :
    Checked G Y (2*a.cfg.m*toll a.cfg) (run a G Y μ l) (Result a G Y l μ) := by
  have sample := prepare_ok v pg pr log len Y
  let data := prepare a G Y l μ
  have nz : NN (Tests.weight data.1 (base Y)) :=
    fun x => mul_nonneg (sample.prob.1 x) (base_unit Y x).1
  apply (sweep_ok pg pr nz v.pos sample.stable v.slot v.k v.sparse len log Y Y le_rfl).thenDo
    (n:=0) le_rfl
  intro U sub o rec'
  exact .done ⟨fun f => ((rec'.len f).trans (colors_size ..)).le,rec'.log,rec'.inside,
    transfer v pr len sample sub rec'⟩

end Lemmata.PerfectComm.Paper.Det
