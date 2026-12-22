module

public import Lemmata.TspBounds.Hamilton.Strip

@[expose] public section

namespace Lemmata.TspBounds

/-! Replace each of the designated edges by a strip. Keep the two
attachments explicit. The other edges remain on the old cities. -/
noncomputable section
namespace Hamilton.Bundle
open Finset TspCount TspCount.Road
variable {C E H : Type} (s : H → Strip)

abbrev Inner := Σ h, (s h).Node
abbrev Town (C : Type) := C ⊕ Inner s
abbrev Link := Σ h, (s h).Link
abbrev Edge (E : Type) := E ⊕ ((H ⊕ H) ⊕ Link s)

variable {s}
def mid (h : H) (x : (s h).Node) : Town s C := .inr ⟨h,x⟩
def entry (h : H) : Edge s E := .inr (.inl (.inl h))
def exit (h : H) : Edge s E := .inr (.inl (.inr h))
def inside (h : H) (e : (s h).Link) : Edge s E := .inr (.inr ⟨h,e⟩)

def old (m : Edge s E → ℕ) (e : E) := m (.inl e)
def put (s : H → Strip) (m : E → ℕ) : Edge s E → ℕ :=
  Sum.elim m (Sum.elim (fun _ => 1) (fun e => (s e.1).base e.2))

variable (s) (G : Road C E) (L : Road C H)

def innerRoad (C : Type) : Road (Town s C) (Link s) :=
  ⟨fun e => mid e.1 ((s e.1).road.src e.2),fun e => mid e.1 ((s e.1).road.dst e.2)⟩
def first : Road (Town s C) H := ⟨fun h => .inl (L.src h),fun h => mid h 0⟩
def finalEdge : Road (Town s C) H := ⟨fun h => .inl (L.dst h),fun h => mid h (s h).last⟩
def bundle := (G.change Sum.inl).join (((first s L).join (finalEdge s L)).join (innerRoad s C))

lemma stable_iff (m : Edge s E → ℕ) (f : Town s C → Prop) :
    (bundle s G L).Stable m f ↔
      G.Stable (old m) (f ∘ Sum.inl) ∧
      (∀ h, 0 < m (entry h) → (f (.inl (L.src h)) ↔ f (mid h 0))) ∧
      (∀ h, 0 < m (exit h) → (f (.inl (L.dst h)) ↔ f (mid h (s h).last))) ∧
      ∀ h, (s h).road.Stable (m ∘ inside h) (f ∘ mid h) := by
  constructor
  · intro a
    exact ⟨fun e => a (.inl e),fun h => a (entry h),fun h => a (exit h),
      fun h e => a (inside h e)⟩
  · rintro ⟨a,b,c,d⟩ (e|((h|h)|⟨h,e⟩))
    · exact a e
    · exact b h
    · exact c h
    · exact d h e

lemma reduce {m : E → ℕ} {f : Town s C → Prop}
    (h : (bundle s G L).Stable (put s m) f) :
    G.Stable m (f ∘ Sum.inl) ∧ L.Stable (fun _ => 1) (f ∘ Sum.inl) ∧
    ∀ a x, f (mid a x) ↔ f (.inl (L.dst a)) := by
  obtain ⟨hg,hl,hr,hi⟩ := (stable_iff s G L _ _).mp h
  have hc (a x) : f (mid a x) ↔ f (mid a 0) :=
    (s a).constant _ (hi a) x
  have ht (a x) : f (mid a x) ↔ f (.inl (L.dst a)) :=
    (hc a x).trans (((hr a Nat.zero_lt_one).trans (hc a _)).symm)
  exact ⟨hg,fun a _ => (hl a Nat.zero_lt_one).trans (ht a _),ht⟩

variable [DecidableEq C] [DecidableEq H] [Fintype H] [Fintype E]

lemma core_deg (m : Edge s E → ℕ) (x : C) :
    (bundle s G L).deg m (.inl x) = G.deg (old m) x +
      ((∑ h, m (entry h) * mark x (L.src h)) + ∑ h, m (exit h) * mark x (L.dst h)) := by
  simp [bundle,join,deg,inc,mark,first,finalEdge,innerRoad,mid,change,old,entry,exit]

lemma core_put (m : E → ℕ) (x : C) :
    (bundle s G L).deg (put s m) (.inl x) = G.deg m x + L.deg (fun _ => 1) x := by
  rw [core_deg]
  simp [deg,inc,old,put,entry,exit,sum_add_distrib]

lemma core_all (x : C) :
    (bundle s G L).deg (fun _ => 1) (.inl x) = G.deg (fun _ => 1) x + L.deg (fun _ => 1) x := by
  rw [core_deg]
  simp [deg,inc,old,sum_add_distrib]

omit [Fintype H] in
lemma mid_mark (a b : H) (x : (s a).Node) (y : (s b).Node) (hab : b ≠ a) :
    mark (mid (C := C) a x) (mid b y) = 0 := by
  have he : mid (C := C) a x ≠ mid b y := by
    intro he
    exact hab (congrArg Sigma.fst (Sum.inr.inj he)).symm
  simp [mark,he]

omit [Fintype H] in
lemma same_mark (a : H) (x y : (s a).Node) :
    mark (mid (C := C) a x) (mid a y) = mark x y := by simp [mark,mid]

lemma inner_deg (m : Edge s E → ℕ) (a : H) (x : (s a).Node) :
    (bundle s G L).deg m (mid a x) =
      m (entry a) * mark x 0 + m (exit a) * mark x (s a).last +
      (s a).road.deg (m ∘ inside a) x := by
  have hz : (G.change Sum.inl).deg (m ∘ Sum.inl) (mid a x) = 0 := by
    simp [deg,inc,mark,mid,change]
  rw [bundle,deg_join,hz,zero_add,deg_join,deg_join]
  congr 1
  · congr 1
    · rw [deg,sum_eq_single a]
      · simp [first,inc,mid,mark,entry]
      · intro b _ hb
        have ha : mark (mid (C := C) a x) (.inl (L.src b)) = 0 := by simp [mark,mid]
        simp [inc,first,ha,mid_mark s a b _ _ hb]
      · simp
    · rw [deg,sum_eq_single a]
      · simp [finalEdge,inc,mid,mark,exit]
      · intro b _ hb
        have ha : mark (mid (C := C) a x) (.inl (L.dst b)) = 0 := by simp [mark,mid]
        simp [inc,finalEdge,ha,mid_mark s a b _ _ hb]
      · simp
  · rw [deg,Fintype.sum_sigma,sum_eq_single a]
    · simp [innerRoad,inc,same_mark,deg,inside]
    · intro b _ hb
      simp [inc,innerRoad,mid_mark s a b _ _ hb]
    · simp

lemma inner_put (m : E → ℕ) (a : H) (x : (s a).Node) :
    (bundle s G L).deg (put s m) (mid a x) = 2 := by
  rw [inner_deg]
  simpa [entry,exit,put,inside,Function.comp_def] using (s a).degree_base x

lemma inner_all (a : H) (x : (s a).Node) :
    (bundle s G L).deg (fun _ => 1) (mid a x) =
      2 + (if (s a).chords = 0 then 0 else 1) := by
  rw [inner_deg,one_mul,one_mul]
  exact (s a).degree_all x

end Hamilton.Bundle
