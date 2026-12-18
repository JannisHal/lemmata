module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Guards

/-! Eight involutions for a layered host, including two new guard letters.
This is the finite reduced-word ball idea of FixedHost.Paired.Letters, with
an additional peeling argument. Starting at any row, at most one incident
letter pops the current stack. Two surviving letters at each row would
therefore give every depth up to the radius on the surviving set. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Equiv
open scoped Classical
namespace LPPCP.Graphic.Stack
open Network (Dart)
variable {g : ℕ}

abbrev State (g : ℕ) := {w : List Dart // w.length ≤ g ∧ w.IsChain (· ≠ ·)}

instance finiteState (g : ℕ) : Fintype (State g) := by
  apply Fintype.ofInjective (fun w : State g => fun i : Fin g => w.val[i.val]?)
  intro x y he; apply Subtype.ext; apply List.ext_getElem?; intro i
  by_cases hi : i < g
  · exact congrFun he ⟨i,hi⟩
  · rw [List.getElem?_eq_none (x.property.1.trans (not_lt.mp hi)),
        List.getElem?_eq_none (y.property.1.trans (not_lt.mp hi))]

abbrev H (g : ℕ) := Perm (State g)
def start (g : ℕ) : State g := ⟨[],by simp⟩

def move (a : Dart) (w : State g) : State g :=
  if h : w.val.head? = some a then ⟨w.val.tail,by
    exact ⟨by rw [List.length_tail]; have := w.property.1; omega,w.property.2.tail⟩⟩
  else if hl : w.val.length < g then ⟨a :: w.val,by
    exact ⟨hl,w.property.2.cons (by intro b hb he; exact h (he.symm ▸ hb))⟩⟩
  else w

lemma push {w : State g} {a : Dart} (h : w.val.head? ≠ some a) (hl : w.val.length < g) :
    (move a w).val = a :: w.val := by simp [move,h,hl]

lemma inverse (a : Dart) : Function.Involutive (move (g := g) a) := by
  intro w; apply Subtype.ext
  by_cases he : w.val.head? = some a
  · obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp he
    have hl := w.property.1; have hc := w.property.2
    rw [hv,List.length_cons] at hl; rw [hv,List.isChain_cons] at hc
    have hu : (move a w).val = v := by simp [move,hv]
    rw [push (by rw [hu]; intro h; exact hc.1 a h rfl) (by rwa [hu]),hu,hv]
  · by_cases hl : w.val.length < g
    · have h := push he hl
      have hm : (move a w).val.head? = some a := by rw [h]; rfl
      rw [move,dite_eq_left hm]; simp [h]
    · simp [move,he,hl]

def step (g : ℕ) (a : Dart) : H g := (inverse a).toPerm _

lemma twice (a : Dart) : step g a * step g a = 1 := Perm.ext (inverse a)

lemma read {L : Type} (e : L ↪ Dart) (w : List L) (hl : w.length ≤ g) (hc : w.IsChain (· ≠ ·)) :
    (((w.map (fun a => step g (e a))).prod) (start g)).val = w.map e := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons] at hl
    have h := ih (by omega) (List.isChain_cons.mp hc).2
    rw [List.map_cons,List.prod_cons,Perm.mul_apply,List.map_cons]
    apply Eq.trans (push ?_ ?_) (congrArg (List.cons (e a)) h)
    · rw [h,List.head?_map]; intro he
      obtain ⟨b,hb,hb'⟩ := Option.map_eq_some_iff.mp he
      exact (List.isChain_cons.mp hc).1 b hb (e.injective hb'.symm)
    · rw [h,List.length_map]; omega

lemma increase {J : Type} (coord : J → H g) {x y : J} {a : Dart}
    (h : coord y = coord x * step g a) (z : State g) :
    (coord y).symm z = move a ((coord x).symm z) := by
  apply (coord y).injective
  rw [Equiv.apply_symm_apply,h,Perm.mul_apply]
  change z = coord x (move a (move a ((coord x).symm z)))
  rw [inverse a,Equiv.apply_symm_apply]

/-- The two letters need not lead to distinct rows; even parallel moves
would be detected by the stack. -/
theorem grow {J : Type} (coord : J → H g) (T : Finset J) (hn : T.Nonempty)
    (moves : ∀ i ∈ T, ∃ a b : Dart, a ≠ b ∧
      (∃ j ∈ T, coord j = coord i * step g a) ∧ (∃ k ∈ T, coord k = coord i * step g b)) :
    g ≤ T.card := by
  obtain ⟨r,hr⟩ := hn
  let z := coord r (start g)
  let depth (j : J) := ((coord j).symm z).val.length
  have covers (n : ℕ) (h : n ≤ g) : ∃ i ∈ T, depth i = n := by
    induction n with
    | zero => exact ⟨r,hr,by simp [depth,z,start]⟩
    | succ n ih =>
      obtain ⟨i,hi,hd⟩ := ih (by omega)
      have go (a : Dart) (hm : ∃ j ∈ T, coord j = coord i * step g a)
          (ha : ((coord i).symm z).val.head? ≠ some a) : ∃ j ∈ T, depth j = n+1 := by
        obtain ⟨j,hj,hc⟩ := hm
        have hl : depth i < g := hd.trans_lt h
        exact ⟨j,hj,by unfold depth; rw [increase coord hc,push ha hl,List.length_cons,← hd]⟩
      obtain ⟨a,b,hab,ha,hb⟩ := moves i hi
      by_cases he : ((coord i).symm z).val.head? = some a
      · exact go b hb (fun h' => hab (Option.some.inj (he.symm.trans h')))
      · exact go a ha he
  have hs : range g ⊆ T.image depth := by
    intro n hn; exact mem_image.mpr (covers n (mem_range.mp hn).le)
  simpa using (card_le_card hs).trans card_image_le

variable {J : Type} [Fintype J] (p : Perm J) (coord : J → H g) (t : J → Bool)

/-- Alternate the two guard letters. Orbit joining does not affect the six
letters already used by the switch pairs and wires. -/
theorem order (ht : ∀ i, t (p i) = !(t i))
    (hp : ∀ i, coord (p i) = coord i * step g (.inl (t i))) :
    ∃ (o : TSP.Tour J) (U : Finset J), U.card*g ≤ Fintype.card J ∧
      (∀ j, j ∉ U → coord (o.val j) = coord j * step g (.inl (t j))) ∧
      (∀ j, o.val.symm j ∉ U → coord (o.val.symm j) = coord j * step g (.inl (!(t j)))) := by
  have back (j) : coord (p.symm j) = coord j * step g (.inl (!(t j))) := by
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [Equiv.symm_apply_apply,ht,Bool.not_not,hp,mul_assoc,twice,mul_one]
  have big (j) : g ≤ (Guards.orbit p j).card := by
    apply grow coord _ ⟨j,mem_filter.mpr ⟨mem_univ _,Perm.SameCycle.rfl⟩⟩
    intro i hi; have h := (mem_filter.mp hi).2
    exact ⟨.inl (t i),.inl (!(t i)),by simp,⟨_,mem_filter.mpr ⟨mem_univ _,h.apply_right⟩,hp i⟩,
      ⟨_,mem_filter.mpr ⟨mem_univ _,h.symm_apply_right⟩,back i⟩⟩
  obtain ⟨o,U,hU,ho⟩ := Guards.join p big
  refine ⟨o,U,hU,fun j hj => by rw [ho j hj,hp],?_⟩
  intro j hj; have h := ho _ hj; rw [Equiv.apply_symm_apply] at h
  rw [show o.val.symm j = p.symm j from (p.eq_symm_apply).mpr h.symm,back]
end LPPCP.Graphic.Stack
