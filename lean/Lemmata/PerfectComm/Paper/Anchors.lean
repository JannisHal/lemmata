module

public import Lemmata.PerfectComm.Paper.Level
public import Lemmata.PerfectComm.Deterministic.AnchorStep

@[expose] public section

/-! The two-anchor cover. Keeping the least label first in each cyclic class of
triples gives the factor 2 while retaining the two explicit triangle searches. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {A D : Finset α} {w : α → ℝ}
  {p : ℝ} {s m : ℕ}

theorem anchors [Fintype α] (h : No9 G) (nn : NN w) (sp : Sparse G w A p)
    (hp : 0 ≤ p) (st : Gᶜ.IsClique (D : Set α)) (sd : D.card ≤ s) :
    ∃ E ⊆ shadow G A D, Weighted.mass w E ≤ 2*p*(s:ℝ)^3 ∧
      ∀ K : Finset α, G.IsClique (K : Set α) →
        ∃ B ⊆ D, B.card ≤ 2 ∧ (K ∩ shadow G A D) \ E ⊆ shadow G A B := by
  let := finiteLabels α
  let E := shadow G A D ∩ Anchors.error G A D
  refine ⟨E,inter_subset_left,?_,?_⟩
  · rw [mul_comm]
    have ds : (D.card:ℝ) ≤ s := by exact_mod_cast sd
    apply (nn.mono inter_subset_right).trans ((Anchors.error_sharp nn sp hp D).trans ?_)
    gcongr
  · intro K cl
    obtain ⟨B,bd,bs,sub⟩ := Anchors.cover h st cl A
    refine ⟨B,bd,bs,Subset.trans ?_ sub⟩
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    obtain ⟨xk,xs⟩ := mem_inter.mp mem
    exact mem_inter.mpr ⟨xk,mem_sdiff.mpr ⟨xs,fun he => out (mem_inter.mpr ⟨xs,he⟩)⟩⟩

lemma anchor_errors [StabGen.Labels α] {L : Finset (Finset α)} (nn : NN w) (hp : 0 ≤ p)
    (sd : D.card ≤ s) (len : L.card ≤ 2*m) (sp : ∀ T ∈ L, Sparse G w T p) :
    Weighted.mass w (Anchors.errors G L D) ≤ 4*m*p*(s:ℝ)^3 := by
  have up := mass_union_le nn (I:=L) (f:=fun T => Anchors.error G T D)
    (fun T ht => Anchors.error_sharp nn (sp T ht) hp D)
  refine up.trans ?_
  have la : (L.card:ℝ) ≤ 2*m := by exact_mod_cast len
  have ds : (D.card:ℝ) ≤ s := by exact_mod_cast sd
  calc
    _ ≤ (2*m:ℝ)*((s:ℝ)^3*(2*p)) := by gcongr
    _ = _ := by ring

end Lemmata.PerfectComm.Paper
