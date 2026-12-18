module

public import Lemmata.PerfectComm.Deterministic.AnchorStep

@[expose] public section

/-! A single color. The current domain V changes after each message.
The set X and both measures are fixed throughout the color's accounting. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable {α : Type} [Fintype α] {G F : SimpleGraph α} {U X D V P T : Finset α}
  {f : Bool} {A : Finset (Finset α)} {p q : ℝ} {μ w z : α → ℝ} {e : ℕ}

namespace High

def cold (F : SimpleGraph α) (w : α → ℝ) (T : Finset α) (q : ℝ) :=
  T \ hot F w T q

omit [Fintype α] in
theorem cold_sparse (nn : NN w) (F : SimpleGraph α) (T : Finset α) (q : ℝ) :
    Sparse F w (cold F w T q) q := by
  intro x hx
  obtain ⟨xt,out⟩ := mem_sdiff.mp hx
  exact (nn.dmono F sdiff_subset x).trans
    (le_of_not_gt (fun h => out (mem_filter.mpr ⟨xt,h⟩)))

variable [Labels α]

def query (F : SimpleGraph α) (f : Bool) (V : Finset α) (w : α → ℝ)
    (T : Finset α) (q : ℝ) (e : ℕ) :=
  Tree.send V f (table F w T q (2^e)) fun B => hot F w T q \ B

theorem query_ok (h : Short (color G f)) (nn : NN w) (pos : 0 < q)
    (pe : 0 < e) (cap : Weighted.mass w T ≤ 2^e*q) (V : Finset α) :
    Checked G V (23*e) (query (color G f) f V w T q e) fun U B =>
      Pack (Piece (color G f) w T q) 12 B ∧
        ∀ x ∈ U, x ∈ hot (color G f) w T q → x ∈ B := by
  have sm : 2 ≤ (2:ℕ)^e :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) pe)
  have menu := table_ok h nn pos sm (by push_cast; exact cap :
    Weighted.mass w T ≤ ((2^e:ℕ):ℝ)*q)
  exact send_cover menu (by positivity) (by rw [← pow_mul,Nat.mul_comm e]) _
    fun B ok => ⟨ok,fun x hx hot => by_contra (fun bad =>
      (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨hot,bad⟩))⟩

end High

structure Slot where
  m : ℕ
  s : ℕ
  k : ℕ
  r : ℕ
  e : ℕ
  θ : ℝ

namespace Slot

def Valid (c : Slot) : Prop :=
  0 < c.m ∧ 0 < c.r ∧ 0 < c.e ∧ c.s+1 ≤ 2^c.r ∧
  0 ≤ c.θ ∧ c.θ ≤ 1 ∧ (c.k:ℝ) ≤ c.s*c.θ

def tol (c : Slot) : ℝ := 1 / 2^c.e

def bits (c : Slot) := 4*c.m*c.r + 23*c.e

def allowance (c : Slot) (p : ℝ) :=
  1 / (2:ℝ)^c.k + (2*c.m:ℝ)*(c.s:ℝ)^3*(6*p) + 24*c.tol

def heavy (c : Slot) (F : SimpleGraph α) (X P : Finset α) (z : α → ℝ) :=
  X.filter fun x => c.θ * Weighted.mass z univ < deg F z P x

variable {c : Slot}

structure Output (c : Slot) (F : SimpleGraph α) (X P : Finset α)
    (μ z : α → ℝ) (p : ℝ) (U R C : Finset α) : Prop where
  small : C.card ≤ 4*c.m+12
  subset : R ⊆ X
  sparse : Sparse F μ R c.tol
  cost : Weighted.mass z (P ∩ shadow F univ C) ≤ 12*c.θ * Weighted.mass z univ
  lost : ∃ E, Weighted.mass μ E ≤ c.allowance p ∧
    ∀ x ∈ U, x ∈ X → x ∉ E → x ∉ shadow F univ C → x ∈ R

theorem loss_le {k : ℕ} (nz : NN z) (st : Fᶜ.IsClique (P : Set α)) (pos : 0 ≤ c.θ)
    {B C : Finset α} (bp : B ⊆ P) (sz : C.card ≤ k)
    (ct : C ⊆ X \ c.heavy F X P z) :
    Weighted.mass z (P ∩ shadow F univ (B ∪ C)) ≤ (k:ℝ)*c.θ * Weighted.mass z univ := by
  have sub : P ∩ shadow F univ (B ∪ C) ⊆ shadow F P C := by
    intro x hx
    obtain ⟨xp,hx⟩ := mem_inter.mp hx
    obtain ⟨_,v,hv,vx⟩ := mem_shadow.mp hx
    have vc := (mem_union.mp hv).resolve_left (fun vb => other (st (bp vb) xp vx.ne) vx)
    exact mem_shadow.mpr ⟨xp,v,vc,vx⟩
  have one (v) (hv : v ∈ C) : deg F z P v ≤ c.θ * Weighted.mass z univ := by
    obtain ⟨vx,lo⟩ := mem_sdiff.mp (ct hv)
    exact le_of_not_gt (fun h => lo (mem_filter.mpr ⟨vx,h⟩))
  rw [mul_assoc]
  exact ((nz.mono sub).trans (mass_shadow nz one)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (mul_nonneg pos (nz.pos _)))

theorem loss_bound (nz : NN z) (st : Fᶜ.IsClique (P : Set α)) (pos : 0 ≤ c.θ)
    {B C : Finset α} (bp : B ⊆ P) (sz : C.card ≤ 12)
    (ct : C ⊆ X \ c.heavy F X P z) :
    Weighted.mass z (P ∩ shadow F univ (B ∪ C)) ≤ 12*c.θ * Weighted.mass z univ := by
  simpa only [Nat.cast_ofNat] using loss_le nz st pos bp sz ct

variable [Labels α]

def run (c : Slot) (F : SimpleGraph α) (f : Bool) (V X P : Finset α)
    (A : Finset (Finset α)) (μ z : α → ℝ) : Tree α (Finset α × Finset α) :=
  let H := c.heavy F X P z
  let D := Dom.greedy F μ H P c.s
  let T := X \ H
  (Anchors.query F f V A D c.m).bind fun W B =>
    (High.query F f W μ T c.tol c.e).bind fun U M =>
      .done U (High.cold F μ T c.tol,B ∪ High.centers F μ T c.tol M)

theorem run_ok (h : Short (color G f)) (prob : Prob μ) (nz : NN z)
    (st : (color G f)ᶜ.IsClique (P : Set α)) (ok : c.Valid) (hp : 0 ≤ p)
    (len : A.card ≤ 2*c.m) (sp : ∀ T ∈ A, Sparse (color G f) μ T p)
    (occ : ∀ x ∈ X, ∃ T ∈ A, x ∈ T) (V : Finset α) :
    Checked G V c.bits (c.run (color G f) f V X P A μ z) fun U pair =>
      c.Output (color G f) X P μ z p U pair.1 pair.2 := by
  obtain ⟨pm,pr,pe,sd,pos,low,enough⟩ := ok
  let F := color G f
  let H := c.heavy F X P z
  let D := Dom.greedy F μ H P c.s
  let T := X \ H
  have nn := prob.1
  have one (S : Finset α) : Weighted.mass μ S ≤ 1 :=
    (nn.mono (subset_univ _)).trans_eq prob.2
  have hi (x) (hx : x ∈ H) : c.θ * Weighted.mass z P < deg F z P x :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (nz.mono (subset_univ _)) pos) (mem_filter.mp hx).2
  obtain ⟨dp,ds⟩ := Dom.size F μ H P c.s
  have ds' : D.card+1 ≤ 2^c.r := (Nat.add_le_add_right ds _).trans sd
  have dst : Fᶜ.IsClique (D : Set α) := fun _ hx _ hy => st (dp hx) (dp hy)
  have tq : 0 < c.tol := by unfold tol; positivity
  have cap : Weighted.mass μ T ≤ 2^c.e*c.tol := (one T).trans_eq (by unfold tol; field_simp)
  unfold run
  dsimp only
  apply (Anchors.query_ok h.nine dst len ds' pr pm V).thenDo (n:=23*c.e) le_rfl
  intro W _ B resp
  apply (High.query_ok h nn tq pe cap W).thenDo (n:=0) le_rfl
  intro U uw M report
  obtain ⟨bd,bs,seen⟩ := resp
  let C := High.centers F μ T c.tol M
  obtain ⟨ct,cs,ce⟩ := High.centers_ok nn tq report.1
  apply Checked.done
  refine ⟨(card_union_le ..).trans (Nat.add_le_add bs cs),sdiff_subset.trans sdiff_subset,
    High.cold_sparse nn _ _ _,loss_bound nz st pos (bd.trans dp) cs ct,?_⟩
  let E := H \ shadow F H D
  let J := Anchors.errors F A D
  let Z := High.missed F μ T c.tol M C
  have el : Weighted.mass μ E ≤ 1 / (2:ℝ)^c.k :=
    (Dom.cover nn nz pos low hi enough).trans (div_le_div_of_nonneg_right (one _) (by positivity))
  have jl := Anchors.errors_light nn hp ds len sp
  refine ⟨(E ∪ J) ∪ Z,(nn.join ..).trans (add_le_add
    ((nn.join ..).trans (add_le_add el jl)) ce),?_⟩
  intro x xu xx out miss
  have em : x ∉ E := fun e => out (mem_union.mpr (.inl (mem_union.mpr (.inl e))))
  have jm : x ∉ J := fun e => out (mem_union.mpr (.inl (mem_union.mpr (.inr e))))
  have zm : x ∉ Z := fun e => out (mem_union.mpr (.inr e))
  have xt : x ∈ T := by
    refine mem_sdiff.mpr ⟨xx,fun xh => ?_⟩
    have cover : x ∈ shadow F H D := by_contra fun no => em (mem_sdiff.mpr ⟨xh,no⟩)
    have xb := seen x (uw xu) (Anchors.in_region (occ x xx) cover jm)
    exact miss (shadow_mono _ le_rfl subset_union_left xb)
  refine mem_sdiff.mpr ⟨xt,fun hot => zm (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨report.2 x xu hot,hot⟩,?_⟩)⟩
  exact fun xc => miss (shadow_mono _ (subset_univ _) subset_union_right xc)

end Slot
end Lemmata.PerfectComm.StabGen
