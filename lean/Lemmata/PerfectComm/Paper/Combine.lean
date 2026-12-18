module

public import Lemmata.PerfectComm.Paper.Mixed

@[expose] public section

/-! Common part of the two merge algorithms. Only the procedure on
unmixed vertices differs between the two versions. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Merge
open Finset Classical
open StabGen (Tree Checked Labels)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
variable {α : Type} {G : SimpleGraph α} {U X Y V Z : Finset α} {w : α → ℝ}
  {l s : Logbook α} {m a t e r b c t' e' : ℕ} {run : Routine α}

abbrev Refiner (α : Type) :=
  Finset α → (α → ℝ) → Finset α → Logbook α → Tree α (Logbook α)

/-- All weights in a refiner are starting weights. -/
structure Ready (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (m a t e : ℕ) (Y : Finset α) (l : Logbook α) : Prop where
  nn : NN w
  pos : 0 < Weighted.mass w V
  subset : Y ⊆ V
  unmixed : Unmixed Y l
  inside : ∀ f T, (f,T) ∈ l → T ⊆ Y
  len : ∀ f, slots f l ≤ 2*m
  log : Logged G w (eta (Weighted.mass w V) e) l
  total : Weighted.mass (damp w a l) Y ≤ twiceLimit (Weighted.mass w V) t

structure Refined (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (m a e t' e' : ℕ) (U : Finset α) (s : Logbook α) : Prop where
  len : ∀ f, slots f s ≤ m
  log : Logged G w (Weighted.mass w V / 2^e') s
  total : Weighted.mass (damp w (2*a) s) U + 8*(m:ℝ)^2*eta (Weighted.mass w V) e ≤ Weighted.mass w V / 2^t'

def Reduces (G : SimpleGraph α) (m a t e t' e' c : ℕ) (refineLists : Refiner α) :=
  ∀ V w Y l, Ready G w V m a t e Y l →
    Checked G Y c (refineLists V w Y l) (Refined G w V m a e t' e')

lemma ready {ρ : Report α} (nn : NN w) (pw : 0 < Weighted.mass w V)
    (h : Combined G w V m a t e r Z ρ) :
    let X := Z \ ρ.1
    let Y := X \ mixed X ρ.2
    Ready G w V m a t e Y (clip Y ρ.2) := by
  intro X Y
  have sub : Y ⊆ X := sdiff_subset
  refine ⟨nn,pw,sub.trans (sdiff_subset.trans h.subset),?_,?_,?_,?_,?_⟩
  · intro x hx
    simp only [clip_hits hx]
    exact separate X ρ.2 x hx
  · intro f T h
    obtain ⟨⟨g,S⟩,_,eq⟩ := List.mem_map.mp h
    cases eq
    exact inter_subset_right
  · exact fun f => (clip_slots ..).le.trans (h.len f)
  · intro f T hm
    obtain ⟨⟨g,S⟩,mem,eq⟩ := List.mem_map.mp hm
    cases eq
    exact (h.log g S mem).sub nn inter_subset_left le_rfl
  · rw [clip_damp]
    exact ((damp_nn nn _ _).mono sub).trans h.total

variable [StabGen.Labels α]

def combine (a t : ℕ) (run : Routine α) (refineLists : Refiner α) : Routine α := fun V w =>
  if 0 < Weighted.mass w V then
    (twice a t run V w).bind fun Z ρ =>
      let X := Z \ ρ.1
      let M := mixed X ρ.2
      let Y := X \ M
      let R := ρ.1 ∪ points X ρ.2
      protect (M ∪ ρ.1) (refineLists V w Y (clip Y ρ.2)) fun U s =>
        let Z' := U ∪ (M ∪ ρ.1)
        .done Z' (R,clip (Z' \ R) s)
  else .done V (∅,[])

theorem combine_ok {refineLists : Refiner α} (go : Stage G m a t e r b run)
    (red : Reduces G m a t e t' e' c refineLists) :
    Stage G m (2*a) t' e' (2*r+4*m^2) (2*b+c) (combine a t run refineLists) := by
  intro V w nn
  unfold combine
  split
  next pw =>
    apply (twice_ok go nn V).bind
    intro Z zv ρ h
    let X := Z \ ρ.1
    let M := mixed X ρ.2
    let Y := X \ M
    let P := points X ρ.2
    have mx : M ⊆ X := mixed_sub ..
    have part : Y ∪ (M ∪ ρ.1) = Z := by
      rw [← union_assoc,sdiff_union_of_subset mx,sdiff_union_of_subset h.held]
    conv => arg 2; rw [← part]
    apply protect_ok (red V w Y (clip Y ρ.2) (ready nn pw h)) (c:=0) le_rfl
    intro U uy s hs
    have kept : U ∪ (M ∪ ρ.1) ⊆ Z := (union_subset_union uy le_rfl).trans part.le
    have pm : P ⊆ M := points_sub ..
    have held : ρ.1 ∪ P ⊆ U ∪ (M ∪ ρ.1) :=
      (union_subset subset_union_right (pm.trans subset_union_left)).trans subset_union_right
    have size := (card_union_le ρ.1 P).trans (Nat.add_le_add h.size (points_size h.len X))
    apply Checked.done
    apply Valid.make pw nn (kept.trans zv) held size
    refine ⟨hs.len,hs.log,?_⟩
    have sub : (U ∪ (M ∪ ρ.1)) \ (ρ.1 ∪ P) ⊆ U ∪ (M \ P) := by
      intro x hx
      simp only [mem_sdiff,mem_union] at hx ⊢
      tauto
    have pp : 0 ≤ eta (Weighted.mass w V) e := by unfold eta; positivity
    have extra := (damp_total nn (2*a) s (M \ P)).trans (mixed_mass nn pp h.log h.len X)
    exact ((damp_nn nn _ _).cover sub).trans ((add_le_add le_rfl extra).trans hs.total)
  next zero =>
    exact .done (Valid.empty (le_antisymm (le_of_not_gt zero) (nn.pos V)))

end Lemmata.PerfectComm.Paper.Merge
