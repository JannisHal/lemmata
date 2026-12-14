module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Permutation

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A cube on s signal labels maps to an s-layer by filling to size s
out of s reserve labels. A common random permutation makes the output
uniform on the entire original ground. Conditional comparisons will
always refer to one fixed map.
-/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {r : ℕ} {γ ν : ℝ} {A : Fin r → Family V} {D : Fin r → Bank V}

structure Panel (F W : Finset V) (s : ℕ) where
  separate : Disjoint F W
  signal : F.card = s
  reserve : W.card = s
  fill : Finset V → Finset V
  inside : ∀ X ⊆ F, fill X ⊆ W
  total : ∀ X ⊆ F, X.card + (fill X).card = s

variable (p : Panel F W s)

def Panel.row (X : Finset V) := X ∪ p.fill X

lemma Panel.sub {X : Finset V} (hx : X ⊆ F) : p.row X ⊆ F ∪ W :=
  union_subset_union hx (p.inside X hx)

lemma Panel.size {X : Finset V} (hx : X ⊆ F) : (p.row X).card = s := by
  rw [row,card_union_of_disjoint (p.separate.mono hx (p.inside X hx)),p.total _ hx]

lemma Panel.keeps {X : Finset V} (hx : X ⊆ F) : p.row X ∩ F = X :=
  BranchingMean.union_inter hx (show p.fill X ⊆ W \ F from
    subset_sdiff.mpr ⟨p.inside X hx,p.separate.symm.mono_left (p.inside X hx)⟩)

def Panel.lift (f : Finset V → ℝ) : Finset V → ℝ := fun X => f (p.row X)

lemma panel_exists (hg : 2*s ≤ G.card) :
    ∃ F W : Finset V, F ∪ W ⊆ G ∧ Nonempty (Panel F W s) := by
  obtain ⟨F,hf,hf'⟩ := exists_subset_card_eq (show s ≤ G.card by omega)
  obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq
    (show s ≤ (G \ F).card by rw [card_sdiff_of_subset hf]; omega)
  have hh (X : Finset V) : ∃ Y ⊆ W, Y.card = s-X.card :=
    exists_subset_card_eq (by omega)
  choose fill hi hc using hh
  obtain ⟨hu,hd⟩ := subset_sdiff.mp hw
  refine ⟨F,W,union_subset hf hu,⟨hd.symm,hf',hw',fill,fun X _ => hi X,?_⟩⟩
  intro X hx
  rw [hc]
  have := card_le_card hx
  omega

lemma push_back (q : ↥(perms G)) (X : Finset V) : push q⁻¹ (push q X) = X := by
  rw [← push_mul,inv_mul_cancel]
  exact image_id

def Panel.rename (q : ↥(perms G)) : Panel (push q F) (push q W) s where
  separate := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp p.separate hy' (push_mem.mp hy)
  signal := (push_card q F).trans p.signal
  reserve := (push_card q W).trans p.reserve
  fill X := push q (p.fill (push q⁻¹ X))
  inside X hx := push_mono q (p.inside _ ((push_mono q⁻¹ hx).trans (push_back q F).le))
  total X hx := by
    have hh := p.total _ ((push_mono q⁻¹ hx).trans (push_back q F).le)
    rw [push_card] at hh ⊢
    exact hh

lemma Panel.rename_row (q : ↥(perms G)) (X : Finset V) :
    (p.rename q).row (push q X) = push q (p.row X) := by
  simp only [rename,row,push_back,push_union]

lemma push_cube (q : ↥(perms G)) (F : Finset V) (f : Finset V → ℝ) :
    mean (push q F) f = mean F (fun X => f (push q X)) := by
  rw [mean,mean,half_total,half_total,push_card]
  congr 1
  refine sum_bij' (fun X _ => push q⁻¹ X) (fun X _ => push q X) ?_ ?_ ?_ ?_ ?_
  · exact fun X hx => mem_powerset.mpr
      ((push_mono q⁻¹ (mem_powerset.mp hx)).trans (push_back q F).le)
  · exact fun X hx => mem_powerset.mpr (push_mono q (mem_powerset.mp hx))
  · intro X _
    simpa only [inv_inv] using push_back q⁻¹ X
  · exact fun X _ => push_back q X
  · intro X _
    rw [show push q (push q⁻¹ X) = X by simpa only [inv_inv] using push_back q⁻¹ X]

variable [Fintype V]

lemma panel_average (hp : F ∪ W ⊆ G) (f : Finset V → ℝ) :
    avg (fun q : ↥(perms G) => mean (push q F) ((p.rename q).lift f)) = layer G s f := by
  simp only [Panel.lift,push_cube,Panel.rename_row]
  simp only [mean,half_total]
  rw [avg_scale,avg_sum F.powerset (fun X (q : ↥(perms G)) => f (push q (p.row X)))]
  have hh (X : Finset V) (hx : X ∈ F.powerset) :
      avg (fun q : ↥(perms G) => f (push q (p.row X))) = layer G s f := by
    rw [orbit_layer ((p.sub (mem_powerset.mp hx)).trans hp),p.size (mem_powerset.mp hx)]
  rw [sum_congr rfl hh, ← half_total]
  exact ber_const F _ _

theorem choose_panel (hg : 2*s ≤ G.card) (hγ : 0 ≤ γ) (hsmall : (r:ℝ)*G.card*γ < ν)
    (h : ∀ j : Fin r, ∀ x ∈ G, γ ≤ density G s (omitLabel (A j) x) → x ∈ (D j).active) :
    ∃ F W, F ∪ W ⊆ G ∧ ∃ p : Panel F W s, ∀ j : Fin r, ∀ x ∈ F,
      x ∉ (D j).active → mean F (p.lift (event (omitLabel (A j) x))) ≤ ν := by
  obtain ⟨F,W,hp,⟨p⟩⟩ := panel_exists hg
  let f (q : ↥(perms G)) (j : Fin r) x :=
    mean (push q F) ((p.rename q).lift (event (unready A D j x)))
  have hn (q) (j) (x) : 0 ≤ f q j x :=
    mean_nn _ (fun _ => by unfold Panel.lift event; split <;> norm_num)
  have hh (j : Fin r) (x : V) (hx : x ∈ G) : avg (fun q => f q j x) ≤ γ := by
    unfold f
    rw [panel_average p hp]
    by_cases ha : x ∈ (D j).active
    · simpa [unready,ha,layer,event] using hγ
    rw [unready,ite_eq_right ha,event_eq]
    exact le_of_not_ge (fun hv => ha (h j x hx hv))
  have hc (j : Fin r) : avg (fun q => ∑ x ∈ G, f q j x) ≤ G.card*γ := by
    rw [avg_sum G (fun x q => f q j x)]
    exact (sum_le_sum (hh j)).trans (by rw [sum_const,nsmul_eq_mul])
  have hu : avg (fun q => ∑ j, ∑ x ∈ G, f q j x) < ν := by
    rw [avg_sum univ (fun j q => ∑ x ∈ G, f q j x)]
    exact lt_of_le_of_lt (sum_le_sum (fun i _ => hc i)) (by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc]; exact hsmall)
  obtain ⟨q,hq⟩ := avg_lt hu
  have hv : push q F ∪ push q W ⊆ G :=
    (push_union q F W).symm.le.trans ((push_mono q hp).trans (push_ground q).le)
  refine ⟨_,_,hv,p.rename q,?_⟩
  intro j x hx ha
  have h1 := single_le_sum (f := f q j) (fun y _ => hn q j y) (hv (mem_union_left _ hx))
  have h2 := single_le_sum (f := fun i => ∑ y ∈ G, f q i y)
    (fun i _ => sum_nonneg fun y _ => hn q i y) (mem_univ j)
  simpa only [f,unready,ite_eq_right ha] using h1.trans (h2.trans hq.le)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
