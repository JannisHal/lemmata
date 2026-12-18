module

public import Lemmata.PerfectComm.Deterministic.Anchors
public import Lemmata.PerfectComm.MergeCheck

@[expose] public section

/-! Deterministic sampling with forbidden pairs.
The state consists of the support seen so far and the signed test weights.
The empirical measure is computed by counting occurrences, with repetitions.
There is no enumeration of samples. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted

variable {α β ι : Type}

/-- Finite optimization. Empty domains use a supplied default. -/
def minimize [Labels α] [LinearOrder β] (A : Finset α) (f : α → β) (z : α) : α :=
  let L := A.filter fun v => ∀ u ∈ A, f v ≤ f u
  if e : L.Nonempty then least L e else z

theorem minimize_spec [Labels α] [LinearOrder β] {A : Finset α}
    (f : α → β) (z : α) (ne : A.Nonempty) :
    minimize A f z ∈ A ∧ ∀ u ∈ A, f (minimize A f z) ≤ f u := by
  obtain ⟨v,hv,lo⟩ := A.exists_min_image f ne
  have e : (A.filter fun x => ∀ u ∈ A, f x ≤ f u).Nonempty :=
    ⟨v,mem_filter.mpr ⟨hv,lo⟩⟩
  simp only [minimize,dite_eq_left e]
  exact mem_filter.mp (least_mem _ e)

variable [Fintype α] [Fintype ι]

def mean (μ f : α → ℝ) : ℝ := ∑ x, μ x * f x

def Prob (μ : α → ℝ) := NN μ ∧ ∑ x, μ x = 1

theorem Prob.upper {μ f : α → ℝ} (p : Prob μ) (b : ∀ x, f x ≤ 1) :
    mean μ f ≤ 1 :=
  (p.1.sum_upper (U := univ) (fun x _ => b x)).trans_eq (by rw [Weighted.mass,p.2,mul_one])

theorem Prob.lower {μ f : α → ℝ} (p : Prob μ) (b : NN f) :
    0 ≤ mean μ f := sum_nonneg fun x _ => mul_nonneg (p.1 x) (b x)

namespace Sample

variable [Labels α] [Nonempty α]
variable {μ : α → ℝ} {M : ℕ} {ρ η : ℝ} {B : α → Finset α}
  {h : ι → α → ℝ} {f : ι → α → ℝ}

def allowed (B : α → Finset α) (S : Finset α) : Finset α :=
  univ \ S.biUnion B

def pick (B : α → Finset α) (h : ι → α → ℝ) (s : Finset α × (ι → ℝ)) : α :=
  minimize (allowed B s.1) (fun v => ∑ j, s.2 j * h j v) (least univ univ_nonempty)

def run (B : α → Finset α) (h : ι → α → ℝ) (ρ : ℝ) : ℕ → Finset α × (ι → ℝ)
  | 0 => (∅,fun _ => 1)
  | i+1 => let s := run B h ρ i
           let v := pick B h s
           (insert v s.1,fun j => s.2 j * (1 + ρ * h j v))

def draw (B : α → Finset α) (h : ι → α → ℝ) (ρ : ℝ) (i : ℕ) :=
  pick B h (run B h ρ i)

def empirical (B : α → Finset α) (h : ι → α → ℝ) (ρ : ℝ) (M : ℕ) (x : α) : ℝ :=
  (∑ i ∈ range M, if draw B h ρ i = x then (1:ℝ) else 0) / M

theorem total (g : α → ℝ) :
    mean (empirical B h ρ M) g = (∑ i ∈ range M, g (draw B h ρ i)) / M := by
  simp only [mean,empirical,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp

theorem prob (pos : 0 < M) : Prob (empirical B h ρ M) := by
  refine ⟨fun x => div_nonneg (sum_nonneg (by intros; split <;> norm_num)) (by positivity),?_⟩
  simpa [mean, (by positivity : (M : ℝ) ≠ 0)] using
    total (B:=B) (h:=h) (ρ:=ρ) (M:=M) (fun _ => 1)

theorem support : (run B h ρ M).1 = (range M).image (draw B h ρ) := by
  induction M with
  | zero => simp [run]
  | succ i ih =>
    rw [run,range_add_one,image_insert]
    exact congrArg (insert (draw B h ρ i)) ih

theorem off {x : α} (e : x ∉ (run B h ρ M).1) : empirical B h ρ M x = 0 := by
  rw [support] at e
  have out (i) (hi : i ∈ range M) : draw B h ρ i ≠ x := fun eq => e (mem_image.mpr ⟨i,hi,eq⟩)
  unfold empirical
  rw [sum_eq_zero (fun i hi => ite_eq_right (out i hi)),zero_div]

structure Settings (μ : α → ℝ) (B : α → Finset α) (ρ η : ℝ) (M : ℕ) : Prop where
  prob : Prob μ
  pos : 0 < ρ
  low : ρ ≤ 1/2
  nonneg : 0 ≤ η
  light : ∀ v, Weighted.mass μ (B v) ≤ η
  enough : M*η ≤ ρ
  symm : ∀ v u, v ∈ B u → u ∈ B v
  irrefl : ∀ v, v ∉ B v

theorem Settings.pick_spec (s : Settings μ B ρ η M) (h : ι → α → ℝ)
    {i : ℕ} (hi : i < M) :
    let S := (run B h ρ i).1
    let w := (run B h ρ i).2
    let v := draw B h ρ i
    (∑ u, if u ∈ allowed B S then 0 else μ u) ≤ ρ ∧ v ∈ allowed B S ∧
      ∀ u ∈ allowed B S, (∑ j, w j * h j v) ≤ ∑ j, w j * h j u := by
  let S := (run B h ρ i).1
  have len : S.card ≤ M := by
    unfold S
    rw [support]
    exact card_image_le.trans (by rw [card_range]; omega)
  have bd : Weighted.mass μ (S.biUnion B) ≤ ρ :=
    (mass_union_le s.prob.1 (I:=S) (f:=B) (fun v _ => s.light v)).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast len) s.nonneg).trans s.enough)
  have ne : (allowed B S).Nonempty := by
    by_contra no
    have sub : (univ : Finset α) ⊆ S.biUnion B :=
      sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp no)
    have big := (s.prob.1.mono sub).trans bd
    rw [Weighted.mass,s.prob.2] at big
    linarith only [big,s.low]
  refine ⟨?_,minimize_spec _ _ ne⟩
  have eq : ∑ u, (if u ∈ allowed B S then 0 else μ u) = Weighted.mass μ (S.biUnion B) := by
    simp only [allowed, mem_sdiff, mem_univ, true_and, ite_not, ← sum_filter, Weighted.mass]
    congr 1
    ext x; simp
  exact eq.le.trans bd

theorem Settings.clear (s : Settings μ B ρ η M) (h : ι → α → ℝ) :
    ∀ x ∈ (run B h ρ M).1, ∀ y ∈ (run B h ρ M).1, y ∉ B x := by
  suffices hh : ∀ m ≤ M, ∀ x ∈ (run B h ρ m).1, ∀ y ∈ (run B h ρ m).1, y ∉ B x
    from hh M le_rfl
  intro m hm
  induction m with
  | zero => simp [run]
  | succ i ih =>
    have avoid := (mem_sdiff.mp (s.pick_spec h hm).2.1).2
    change ∀ x ∈ insert (draw B h ρ i) (run B h ρ i).1,
      ∀ y ∈ insert (draw B h ρ i) (run B h ρ i).1, y ∉ B x
    intro x hx y hy adj
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact s.irrefl _ adj
    · exact avoid (mem_biUnion.mpr ⟨y,hy,s.symm _ _ adj⟩)
    · exact avoid (mem_biUnion.mpr ⟨x,hx,adj⟩)
    · exact ih (by omega) x hx y hy adj

theorem Settings.estimate (s : Settings μ B ρ η M) (pos : 0 < M)
    (log : Real.log (Fintype.card ι) < M*ρ^2)
    (bounded : ∀ j v, |h j v| ≤ 1) (width : ∀ j v u, h j v - h j u ≤ 1)
    (zero : ∀ j, mean μ (h j) = 0) (j : ι) :
    mean (empirical B h ρ M) (h j) ≤ 4*ρ := by
  rw [total,div_le_iff₀ (by positivity : (0:ℝ) < M)]
  let w (i : ℕ) := (run B h ρ i).2
  have nw (i : ℕ) (l : ι) : 0 ≤ w i l := by
    induction i with
    | zero => simp [w,run]
    | succ i ih =>
      apply mul_nonneg ih
      have low := (abs_le.mp (bounded l (draw B h ρ i))).1
      change 0 ≤ 1 + ρ * h l (draw B h ρ i)
      nlinarith only [low,s.pos,s.low]
  refine GreedySample.signed_sum (M:=M) (fun i l => h l (draw B h ρ i)) w
    s.pos s.low log (fun _ _ l => bounded l _) (fun _ => rfl) (fun _ _ _ => rfl) ?_ j
  intro i hi
  obtain ⟨small,_,least⟩ := s.pick_spec h hi
  exact GreedySample.greedy_step μ s.prob.1 s.prob.2 h zero width (w i) (nw i)
    _ small _ least


def signed (μ : α → ℝ) (f : ι → α → ℝ) (j : Bool × ι) (x : α) : ℝ :=
  if j.1 then f j.2 x - mean μ (f j.2) else mean μ (f j.2) - f j.2 x

def measure (μ : α → ℝ) (B : α → Finset α) (ρ : ℝ) (M : ℕ) (f : ι → α → ℝ) :=
  empirical B (signed μ f) ρ M

def points (μ : α → ℝ) (B : α → Finset α) (ρ : ℝ) (M : ℕ) (f : ι → α → ℝ) :=
  (run B (signed μ f) ρ M).1

theorem Settings.accurate (s : Settings μ B ρ η M) (pos : 0 < M)
    (log : Real.log (Fintype.card (Bool × ι)) < M*ρ^2)
    (unit : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (i : ι) :
    |mean (measure μ B ρ M f) (f i) - mean μ (f i)| ≤ 4*ρ := by
  let ν := measure μ B ρ M f
  have pn : Prob ν := Sample.prob pos
  have cent (j : Bool × ι) : mean μ (signed μ f j) = 0 := by
    rcases j with ⟨b,j⟩
    cases b <;> simp only [mean,signed,Bool.false_eq_true,↓reduceIte,mul_sub,sum_sub_distrib,
      ← sum_mul,s.prob.2,one_mul,sub_self]
  have bd (j : Bool × ι) (x : α) : |signed μ f j x| ≤ 1 := by
    obtain ⟨l,r⟩ := unit j.2 x
    have a := s.prob.lower (f:=f j.2) (fun y => (unit _ y).1)
    have b := s.prob.upper (f:=f j.2) (fun y => (unit _ y).2)
    rw [abs_le]
    unfold signed
    split <;> constructor <;> linarith
  have wid (j : Bool × ι) (x y : α) : signed μ f j x - signed μ f j y ≤ 1 := by
    obtain ⟨l,r⟩ := unit j.2 x
    obtain ⟨l',r'⟩ := unit j.2 y
    unfold signed
    split <;> linarith
  have up : mean ν (signed μ f (true,i)) ≤ 4*ρ := s.estimate pos log bd wid cent _
  have dn : mean ν (signed μ f (false,i)) ≤ 4*ρ := s.estimate pos log bd wid cent _
  simp only [mean,signed,Bool.false_eq_true,↓reduceIte,mul_sub,sum_sub_distrib,← sum_mul,
    pn.2,one_mul] at up dn
  change |mean ν (f i) - mean μ (f i)| ≤ 4*ρ
  unfold mean
  exact abs_le.mpr ⟨by linarith only [dn],up⟩

end Sample
end Lemmata.PerfectComm.StabGen
