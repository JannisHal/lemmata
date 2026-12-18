module

public import Lemmata.PerfectComm.Deterministic.Marked

@[expose] public section

/-! Compress one orientation, retaining an arbitrary public discount t
from the other orientation. This lets us process the two orientations
sequentially without a reserve. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots demand)
open Lemmata.PerfectComm (Perfect)
open Tests

variable {α : Type} {G F : SimpleGraph α} {l r : Logbook α} {f : Bool}
  {U V X : Finset α} {a : Plan} {μ ν t : α → ℝ} {d : α → ℕ} {q p : ℝ}

def mask (V : Finset α) (t : α → ℝ) (x : α) := if x ∈ V then t x else 0

def bill (μ t : α → ℝ) (q : ℝ) (V : Finset α) (d : α → ℕ) :=
  Weighted.mass (fun x => μ x * (t x * q ^ d x)) V

theorem mask_unit (V : Finset α) (pt : UnitWeight t) : UnitWeight (mask V t) := by
  intro x
  by_cases hx : x ∈ V <;> simp [mask,hx,pt x]

theorem bill_nn (pr : NN μ) (pt : UnitWeight t) (pq : 0 < q)
    (V : Finset α) (d : α → ℕ) : 0 ≤ bill μ t q V d :=
  sum_nonneg (fun x _ => mul_nonneg (pr x) (mul_nonneg (pt x).1 (pow_nonneg pq.le _)))

variable [Fintype α]

theorem mask_eq (μ t : α → ℝ) (q : ℝ) (V : Finset α) (d : α → ℕ) :
    mean μ (fun x => mask V t x * q^d x) = bill μ t q V d := by
  simp only [mean,bill,mask,Weighted.mass,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_mem,univ_inter]

theorem bill_outside (pr : NN μ) (pt : UnitWeight t) (pq : 0 < q) (sq : q ≤ 1)
    (sub : U ⊆ V) {g : α → ℕ} {E : Finset α}
    (dom : ∀ x ∈ U, x ∉ E → d x ≤ g x) :
    bill μ t q U g ≤ mean μ (fun x => mask V t x * q^d x) + Weighted.mass μ E := by
  rw [mask_eq]
  let w (a : α → ℕ) (x : α) := μ x * (t x * q^a x)
  have nn (a : α → ℕ) : NN (w a) := fun x => mul_nonneg (pr x) (term pt pq sq x (a x)).1
  apply ((nn g).diff U E).trans
  apply add_le_add
  · apply le_trans _ ((nn d).mono ((sdiff_subset (t:=E)).trans sub))
    apply sum_le_sum
    intro x hx
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one pq.le sq (dom x xu out)) (pt x).1) (pr x)
  · exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left
      (term pt pq sq x (g x)).2 (pr x)).trans_eq (mul_one _)

namespace Plan

structure Result (a : Plan) (G : SimpleGraph α) (f : Bool) (V : Finset α)
    (μ t : α → ℝ) (d : α → ℕ) (U : Finset α) (r : Logbook α) : Prop where
  length : r.length = a.cfg.m
  lane : ∀ b S, (b,S) ∈ r → b = f ∧ S ⊆ V
  log : Logged G μ a.cfg.tol r
  cost : bill μ t a.q U (fun x => hits f x r) ≤ (17/16:ℝ)*bill μ t a.q V d + a.error

def active (V : Finset α) (d : α → ℕ) := V.filter fun x => 0 < d x

theorem finish {R : α → Finset ℕ} {h : ℕ → Finset α}
    (v : a.Valid (Fintype.card α)) (pr : Prob μ) (pn : NN ν) (pt : UnitWeight t)
    (sub : U ⊆ V)
    (rep : Sweep.Report a.cfg G f (active V d) μ (weight ν (mask V t)) a.p a.q R a.cfg.m U r h)
    (acc : Accurate μ ν (color G f) a.q (mask V t) d a.cfg.m a.ρ)
    (valid : ∀ x, R x ⊆ range a.cfg.m) (matchR : ∀ x, ν x ≠ 0 → (R x).card = d x)
    (small : ∀ x, d x ≤ a.cfg.m) : Result a G f V μ t d U r := by
  refine ⟨rep.length,fun b T ht => ⟨(rep.lane b T ht).1,
    (rep.lane b T ht).2.trans (filter_subset ..)⟩,rep.log,?_⟩
  obtain ⟨k,pk,tiny,rate⟩ := v.rate
  have bound := transfer rep v.pos v.disc pn (mask_unit V pt) valid matchR pk tiny rate acc small v.step.le
  rw [mask_eq] at bound
  obtain ⟨E,em,cov⟩ := rep.cover
  let d' (x : α) := min (d x) (Sweep.remaining (color G f) h a.cfg.m x)
  have dom (x) (hx : x ∈ U) (good : x ∉ E) : d' x ≤ hits f x r := by
    by_cases pos : 0 < d x
    · exact min_le_of_right_le (cov x hx (mem_filter.mpr ⟨sub hx,pos⟩) good)
    · exact min_le_of_left_le (by omega)
  apply (bill_outside pr.1 pt v.pos v.disc sub dom).trans
  exact (add_le_add bound em).trans_eq (by unfold error; ring)

variable [Labels α] [Nonempty α]

def run (a : Plan) (G : SimpleGraph α) (f : Bool) (V : Finset α)
    (l : Logbook α) (μ t : α → ℝ) : Tree α (Logbook α) :=
  let F := color G f
  let d := demand f l
  let z := mask V t
  let I := Tests.test F a.q z d a.cfg.m
  let B := Marked.avoid G l
  let S := Sample.points μ B a.ρ a.M I
  let ν := Sample.measure μ B a.ρ a.M I
  let R := Paint.assigned F a.cfg.m (Marked.requests l f S)
  (Sweep.run a.cfg G f V (active V d) (lane l f) μ (weight ν z) a.q R a.cfg.m).bind
    fun U r => .done U r.1

theorem run_ok (v : a.Valid (Fintype.card α)) (pg : Perfect G) (pr : Prob μ)
    (log : Logged G μ a.p l) (len : ∀ g, slots g l ≤ 2*a.cfg.m)
    (pt : UnitWeight t) (f : Bool) (V : Finset α) :
    Checked G V (a.cfg.m*a.cfg.bits) (a.run G f V l μ t)
      (a.Result G f V μ t (demand f l)) := by
  let F := color G f
  let d := demand f l
  let z := mask V t
  let I := Tests.test F a.q z d a.cfg.m
  let B := Marked.avoid G l
  let S := Sample.points μ B a.ρ a.M I
  let ν := Sample.measure μ B a.ρ a.M I
  let R := Paint.assigned F a.cfg.m (Marked.requests l f S)
  have set := Marked.settings v pr log len
  have clear : Lemmata.PerfectComm.Colored.Clear G l S :=
    Marked.clear (set.clear (Sample.signed μ I))
  have prob : Prob ν := Sample.prob v.many
  have load := Marked.load (len f) clear
  have perfect := Lemmata.PerfectComm.Colored.perfect_color pg f
  have st (j) (hj : j < a.cfg.m) : Fᶜ.IsClique (Sweep.members R j : Set α) :=
    Paint.assigned_stable perfect load hj
  have one : UnitWeight z := mask_unit V pt
  have nz : NN (weight ν z) := fun x => mul_nonneg (prob.1 x) (one x).1
  have sz := (lane_size l f).trans (len f)
  have sp (T) (ht : T ∈ lane l f) : Sparse F μ T a.p := log f T (lane_mem.mp ht)
  have occ (x) (hx : x ∈ active V d) : ∃ T ∈ lane l f, x ∈ T := by
    have pos : 0 < hits f x l / 2 := (mem_filter.mp hx).2
    exact lane_hits (by omega)
  have run := Sweep.run_ok ((clean_of_perfect pg).color f) pr nz v.pos st v.slot v.sparse
    sz sp occ V le_rfl
  apply run.thenDo (n:=0) le_rfl
  intro U sub o report
  have acc := construct set v.many (Marked.log_bound v) one v.pos v.disc F d
  have matchR (x) (px : ν x ≠ 0) : (R x).card = d x := by
    have xs : x ∈ S := by_contra (fun bad => px (Sample.off bad))
    exact (Paint.assigned_card perfect load x).trans (ite_eq_left xs)
  exact .done (finish v pr prob.1 pt sub report acc
    (fun x => filter_subset ..) matchR (Marked.size (len f)))

end Plan
end Lemmata.PerfectComm.StabGen
