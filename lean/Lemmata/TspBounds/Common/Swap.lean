module

public import Lemmata.TspBounds.Common.Components
public import Lemmata.TspBounds.Common.Cuts
public import Lemmata.TspBounds.Common.Paths

@[expose] public section

namespace Lemmata.TspBounds

/-! Merging two permutation cycles by swapping successors. A cut fixed
by the new permutation was fixed by the old one and agrees at the two
endpoints. In particular the number of cycles strictly decreases. -/
noncomputable section
namespace TspCount.Merge
open Finset Road
variable {V : Type} [Fintype V] [DecidableEq V]
variable {p q : Equiv.Perm V} {a b : V} {f : V → Prop}

def arrow (p : Equiv.Perm V) : Road V V := ⟨id,p⟩
def Fixed (p : Equiv.Perm V) (f : V → Prop) : Prop := ∀ v, f v ↔ f (p v)
def cell (p : Equiv.Perm V) := (arrow p).part (fun _ => 1)
def number (p : Equiv.Perm V) := #(univ.image (cell p))
def swap (p : Equiv.Perm V) (a b : V) := (Equiv.swap a b).trans p
def value (p : Equiv.Perm V) (D : V → V → ℝ) := ∑ x, D x (p x)

omit [DecidableEq V] in
lemma cell_eq : cell p a = cell p b ↔ ∀ f, Fixed p f → (f a ↔ f b) := by
  rw [cell,Road.part_eq]
  exact ⟨fun h f hf => h f (fun v _ => hf v),fun h f hf => h f (fun v => hf v Nat.zero_lt_one)⟩

omit [DecidableEq V] in
lemma cell_step (p : Equiv.Perm V) (v) : cell p v = cell p (p v) :=
  cell_eq.mpr fun _ h => h v

lemma even (p : Equiv.Perm V) (x) : Even ((arrow p).deg (fun _ => 1) x) := by
  have he (v) : x = p v ↔ p.symm x = v := p.symm_apply_eq.symm
  simp [arrow,deg,inc,mark,sum_add_distrib,he]
  rw [sum_eq_single x]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

lemma inherit_fixed (hn : cell p a ≠ cell p b) (h : Fixed (swap p a b) f) :
    Fixed p f ∧ (f a ↔ f b) := by
  have off (v) (ha : v ≠ a) (hb : v ≠ b) : f v ↔ f (p v) := by
    simpa [swap,Equiv.swap_apply_of_ne_of_ne ha hb] using h v
  have keep (i j) (hne : cell p i ≠ cell p j)
      (ho : ∀ v, v ≠ i → v ≠ j → (f v ↔ f (p v))) : f i ↔ f (p i) := by
    let g (v : V) := f v ∧ cell p v = cell p i
    have hg : g i ↔ g (p i) := by
      refine no_single (even p) g i rfl ?_
      intro v hv _
      change g v ↔ g (p v)
      simp only [g,← cell_step p v]
      by_cases hj : v = j
      · simp [hj,hne.symm]
      exact and_congr_left' (ho v hv hj)
    simpa only [g,← cell_step p i,and_true] using hg
  have ha := keep a b hn off
  have hb := keep b a hn.symm (fun v h₁ h₂ => off v h₂ h₁)
  constructor
  · intro v
    by_cases h₁ : v = a
    · exact h₁.symm ▸ ha
    by_cases h₂ : v = b
    · exact h₂.symm ▸ hb
    exact off v h₁ h₂
  · exact (show f a ↔ f (p b) by simpa [swap] using h a).trans hb.symm

lemma number_lt (sub : ∀ g, Fixed q g → Fixed p g)
    (hne : cell p a ≠ cell p b) (he : cell q a = cell q b) : number q < number p := by
  classical
  let S := univ.image (cell p)
  have ex (C) : ∃ v, C ∈ S → cell p v = C := by
    by_cases hc : C ∈ S
    · obtain ⟨v,_,hv⟩ := mem_image.mp hc
      exact ⟨v,fun _ => hv⟩
    exact ⟨a,fun h => (hc h).elim⟩
  choose v hv using ex
  let u (C) := cell q (v C)
  have hu (x) : u (cell p x) = cell q x := cell_eq.mpr fun g hg =>
    cell_eq.mp (hv _ (mem_image_of_mem _ (mem_univ x))) g (sub g hg)
  have hs : univ.image (cell q) ⊆ S.image u := by
    intro C hc
    obtain ⟨x,_,rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ _),hu x⟩
  refine lt_of_le_of_lt (card_le_card hs) (lt_of_le_of_ne card_image_le ?_)
  intro ht
  exact hne (card_image_iff.mp ht (mem_image_of_mem _ (mem_univ a)) (mem_image_of_mem _ (mem_univ b))
    (by rw [hu,hu,he]))

lemma drop (h : cell p a ≠ cell p b) : number (swap p a b) < number p :=
  number_lt (fun _ hg => (inherit_fixed h hg).1) h
    (cell_eq.mpr fun _ hg => (inherit_fixed h hg).2)

lemma swap_value {D : V → V → ℝ} (hd : Metric D) (p : Equiv.Perm V) (a b : V) :
    value (swap p a b) D ≤ value p D + 2 * D a b := by
  let e := Equiv.swap a b
  have he (x) : D x (p (e x)) ≤ D (e x) (p (e x)) +
      ((if a = x then D a b else 0) + if b = x then D a b else 0) := by
    have hx : D x (e x) ≤ ((if a = x then D a b else 0) + if b = x then D a b else 0) := by
      by_cases ha : x = a
      · subst x
        by_cases hb : b = a
        · subst b; simp [e,hd.self]
        simp [e,hb]
      by_cases hb : x = b
      · subst x; simp [e,Ne.symm ha,hd.symm b a]
      simp [e,Equiv.swap_apply_of_ne_of_ne ha hb,hd.self,Ne.symm ha,Ne.symm hb]
    exact (hd.triangle _ (e x) _).trans (by rw [add_comm]; exact add_le_add le_rfl hx)
  refine (sum_le_sum (s := univ) (fun x _ => he x)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp e (fun x => D x (p x))]
  simp [value,two_mul]

end TspCount.Merge
