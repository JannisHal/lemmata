module

public import Lemmata.PerfectComm.Paper.Anchors
public import Lemmata.PerfectComm.Paper.Index

@[expose] public section

/-! A deterministic color step in Appendix E. The first message
certifies a union of at most 4m anchor neighborhoods. The rooted
sparsification needs at most ten more. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {U X V D P T : Finset α}
  {f : Bool} {A : Finset (Finset α)} {p : ℝ} {μ z : α → ℝ} {c : Slot}

def toll (c : Slot) := 4*c.m*c.r + H c.e c.k
def allowance (c : Slot) (p : ℝ) := 20 / (2:ℝ)^c.k + 4*c.m*p*(c.s:ℝ)^3

structure Output (c : Slot) (F : SimpleGraph α) (X P : Finset α)
    (μ z : α → ℝ) (p : ℝ) (U R C : Finset α) : Prop where
  small : C.card ≤ 4*c.m+10
  subset : R ⊆ X
  sparse : Sparse F μ R c.tol
  cost : Weighted.mass z (P ∩ shadow F univ C) ≤ 10*c.θ * Weighted.mass z univ
  lost : ∃ E, Weighted.mass μ E ≤ allowance c p ∧
    ∀ x ∈ U, x ∈ X → x ∉ E → x ∉ shadow F univ C → x ∈ R

variable [StabGen.Labels α]

def slot (c : Slot) (F : SimpleGraph α) (f : Bool) (V X P : Finset α)
    (A : Finset (Finset α)) (μ z : α → ℝ) : Tree α (Finset α × Finset α) :=
  let crowded := c.heavy F X P z
  let D := Dom.greedy F μ crowded P c.s
  let T := X \ crowded
  (Anchors.query F f V A D c.m).bind fun W B =>
    (Index.query F f W T μ 1 c.e c.k).bind fun U M =>
      let desc := Index.select F μ T M
      .done U (Index.listed F μ T c.tol desc.1,B ∪ desc.2)

theorem slot_ok (pg : Perfect G) (pr : Prob μ) (nz : NN z)
    (st : (color G f)ᶜ.IsClique (P : Set α)) (ok : c.Valid) (hk : 1 ≤ c.k)
    (hp : 0 ≤ p) (len : A.card ≤ 2*c.m) (sp : ∀ T ∈ A, Sparse (color G f) μ T p)
    (occ : ∀ x ∈ X, ∃ T ∈ A, x ∈ T) (V : Finset α) :
    Checked G V (toll c) (slot c (color G f) f V X P A μ z) fun U pair =>
      Output c (color G f) X P μ z p U pair.1 pair.2 := by
  obtain ⟨pm,pl,_,sd,pos,low,enough⟩ := ok
  let F := color G f
  let C := c.heavy F X P z
  let D := Dom.greedy F μ C P c.s
  let T := X \ C
  have nn := pr.1
  have one (S : Finset α) : Weighted.mass μ S ≤ 1 :=
    (nn.mono (subset_univ _)).trans_eq pr.2
  have hi (x) (hx : x ∈ C) : c.θ * Weighted.mass z P < deg F z P x :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (nz.mono (subset_univ _)) pos) (mem_filter.mp hx).2
  obtain ⟨dp,ds⟩ := Dom.size F μ C P c.s
  have ds' : D.card+1 ≤ 2^c.r := (Nat.add_le_add_right ds _).trans sd
  have dst : Fᶜ.IsClique (D : Set α) := fun _ hx _ hy => st (dp hx) (dp hy)
  have short := (clean_of_perfect pg).color f
  unfold slot
  dsimp only
  apply (Anchors.query_ok short.nine dst len ds' pl pm V).bind
  intro W _ B resp
  apply (Index.query_ok pg nn zero_lt_one (one T) c.e hk f W).thenDo (n:=0) le_rfl
  intro U uw M report
  obtain ⟨bd,bs,seen⟩ := resp
  let d := Index.select F μ T M
  have pt : 0 < c.tol := by unfold Slot.tol; positivity
  obtain ⟨rt,sp',dt,cs,ce,kept⟩ := Index.rooted nn pt (by positivity) report.1
  have loss : Weighted.mass z (P ∩ shadow F univ (B ∪ d.2)) ≤ 10*c.θ * Weighted.mass z univ := by
    simpa only [Nat.cast_ofNat] using Slot.loss_le nz st pos (bd.trans dp) cs dt
  apply Checked.done
  refine ⟨(card_union_le ..).trans (Nat.add_le_add bs cs),rt.trans sdiff_subset,sp',loss,?_⟩
  let E := C \ shadow F C D
  let J := Anchors.errors F A D
  let Z := Index.missed F T M d
  have el : Weighted.mass μ E ≤ 1 / (2:ℝ)^c.k :=
    (Dom.cover nn nz pos low hi enough).trans (div_le_div_of_nonneg_right (one _) (by positivity))
  have jl := anchor_errors nn hp ds len sp
  refine ⟨(E ∪ J) ∪ Z,(nn.join ..).trans (add_le_add
    ((nn.join ..).trans (add_le_add el jl)) ce |>.trans_eq (by unfold allowance; ring)),?_⟩
  intro x xu xx out miss
  obtain ⟨outside,zm⟩ := notMem_union.mp out
  obtain ⟨em,jm⟩ := notMem_union.mp outside
  have xt : x ∈ T := by
    refine mem_sdiff.mpr ⟨xx,fun xh => ?_⟩
    have cover : x ∈ shadow F C D := by_contra fun no => em (mem_sdiff.mpr ⟨xh,no⟩)
    have xb := seen x (uw xu) (Anchors.in_region (occ x xx) cover jm)
    exact miss (shadow_mono _ le_rfl subset_union_left xb)
  apply kept x xt _ zm (fun xc => miss (shadow_mono _ (subset_univ _) subset_union_right xc))
  intro hot
  rw [report.2] at xu
  exact by_contra fun h => (mem_sdiff.mp xu).2 (mem_sdiff.mpr ⟨hot,h⟩)

end Lemmata.PerfectComm.Paper.Det
