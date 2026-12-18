module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Paths
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The actual finite simple graphs, degrees, possible neighbors, label
locality and exact vertex counts, uniformly in the padding. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic.Network
open Core
variable {A R : Type} (P : Network A R)

def attach (x : Core A R) (F : Finset (Core A R)) : Finset P.V :=
  match P.exit x with
  | none => F.map Function.Embedding.inl
  | some (l,b) => insert (P.mid l (P.stop l b)) (F.map Function.Embedding.inl)

lemma attach_size (x : Core A R) (F : Finset (Core A R)) :
    (P.attach x F).card = F.card + Frame.exposed x := by
  have h (l : Link A R) (b : Bool) : P.mid l (P.stop l b) ∉ F.map Function.Embedding.inl := by simp [mid]
  cases x with
  | gate j b => cases b <;> simp [attach,Frame.exit,h,Frame.exposed]
  | _ => simp [attach,Frame.exit,h,Frame.exposed]

lemma attach_mid (x : Core A R) (F : Finset (Core A R)) (l : Link A R) (i : P.Ix l) :
    P.mid l i ∈ P.attach x F ↔ ∃ b, x = P.port l b ∧ i = P.stop l b := by
  unfold attach; simp only [← P.exit_iff]; cases he : P.exit x with
  | none => simp [mid]
  | some u =>
    obtain ⟨k,c⟩ := u
    by_cases h : k = l
    · subst k; simp [mid]
    · have h' : P.mid l i ≠ P.mid k (P.stop k c) := fun hh => h (congrArg Sigma.fst (Sum.inr.inj hh.symm))
      rw [mem_insert,or_iff_right h']; simp [mid,h]

lemma attach_core (x y : Core A R) (F : Finset (Core A R)) :
    P.atCore y ∈ P.attach x F ↔ y ∈ F := by
  unfold attach; split <;> simp [atCore,mid]

def nb (s : A → Bool) : P.V → Finset P.V
  | .inl x => P.attach x (P.base s x)
  | .inr ⟨l,i⟩ => P.line l i

lemma symm (s : A → Bool) {x y : P.V} (h : y ∈ P.nb s x) : x ∈ P.nb s y := by
  rcases x with x|⟨l,i⟩ <;> rcases y with y|⟨k,j⟩
  · exact (P.attach_core ..).mpr (P.base_symm s ((P.attach_core ..).mp h))
  · exact (P.line_core ..).mpr ((P.attach_mid ..).mp h)
  · exact (P.attach_mid ..).mpr ((P.line_core ..).mp h)
  · exact P.line_symm h

def graph (s : A → Bool) : SimpleGraph P.V where
  Adj x y := y ∈ P.nb s x
  symm := ⟨fun _ _ h => P.symm s h⟩
  loopless := ⟨by
    rintro (x|⟨l,i⟩) h
    · exact P.base_irrefl s x ((P.attach_core ..).mp h)
    · exact P.line_irrefl _ _ h⟩

variable (s : A → Bool)

lemma core (x y : Core A R) : (P.graph s).Adj (P.atCore x) (P.atCore y) ↔ y ∈ P.base s x :=
  P.attach_core ..

lemma internal (l : Link A R) (i : P.Ix l) (y : P.V) :
    (P.graph s).Adj (P.mid l i) y ↔ y ∈ P.line l i := Iff.rfl

lemma port_edge (l : Link A R) (b : Bool) :
    (P.graph s).Adj (P.atCore (P.port l b)) (P.mid l (P.stop l b)) :=
  (P.attach_mid ..).mpr ⟨b,rfl,rfl⟩

lemma along {l : Link A R} {i j : P.Ix l} (h : i.val+1 = j.val) :
    (P.graph s).Adj (P.mid l i) (P.mid l j) :=
  P.mem_line.mpr (.inr (.inl (P.consecutive h).1.symm))

lemma core_degree (x : Core A R) : (P.nb s (P.atCore x)).card = 3 := by
  rw [atCore,nb,attach_size]; exact P.base_degree s x

theorem degrees (x : P.V) : (P.nb s x).card ≤ 3 ∧ (P.cubic → (P.nb s x).card = 3) := by
  rcases x with x|⟨l,i⟩
  · exact ⟨(P.core_degree s x).le,fun _ => P.core_degree s x⟩
  · change (P.line l i).card ≤ 3 ∧ _
    rw [P.line_card]; constructor
    · split <;> decide
    · intro h; exact (P.line_card l i).trans (ite_eq_left h)

def possible : P.V → Finset P.V
  | .inl x => P.attach x (P.options x)
  | .inr ⟨l,i⟩ => P.line l i

lemma possible_size (x : P.V) : (P.possible x).card ≤ 5 := by
  rcases x with x|⟨l,i⟩
  · rw [possible,attach_size]
    have hb : Frame.exposed x ≤ 1 := by cases x <;> simp [Frame.exposed]
    have := P.options_card x; omega
  · rw [possible,line_card]; split <;> decide

lemma covers {x y : P.V} (h : (P.graph s).Adj x y) : y ∈ P.possible x := by
  rcases x with x|⟨l,i⟩
  · rcases y with y|⟨k,j⟩
    · exact (P.attach_core ..).mpr (P.candidates s x ((P.core s _ _).mp h))
    · exact (P.attach_mid ..).mpr ((P.attach_mid ..).mp h)
  · exact h

def readSet : P.V → Finset A
  | .inl x => P.reads x
  | .inr _ => ∅

lemma width (x : P.V) : (P.readSet x).card ≤ 2 := by
  rcases x with x|x
  · exact P.reads_card x
  · simp [readSet]

lemma local_nb (x : P.V) {s t : A → Bool} (h : ∀ a ∈ P.readSet x, s a = t a) :
    P.nb s x = P.nb t x := by
  rcases x with x|⟨l,i⟩
  · rw [nb,nb,P.local_base x h]
  · rfl

/-- Edge status is readable on a common set of at most `2*k` word positions
per initial vertex, even if the padded guard is arbitrarily long. -/
theorem scope {I : Type} {k : ℕ} (label : (I → Bool) → A → Bool)
    (hl : ∀ a, ∃ S : Finset I, S.card ≤ k ∧ ∀ x y, (∀ i ∈ S, x i = y i) → label x a = label y a)
    (u : P.V) : ∃ T : Finset I, T.card ≤ 2*k ∧ ∀ x y, (∀ i ∈ T, x i = y i) →
       ∀ v, (P.graph (label x)).Adj u v ↔ (P.graph (label y)).Adj u v := by
  choose S hs he using hl
  refine ⟨(P.readSet u).biUnion S,card_biUnion_le.trans ?_,?_⟩
  · exact (sum_le_card_nsmul _ (fun a => (S a).card) k (fun a _ => hs a)).trans
      (Nat.mul_le_mul_right _ (P.width _))
  · intro x y h v; change v ∈ P.nb (label x) u ↔ v ∈ P.nb (label y) u
    rw [P.local_nb u (s := label x) (t := label y) (fun a ha => he a _ _
      (fun i hi => h i (mem_biUnion.mpr ⟨a,ha,hi⟩)))]

variable [Fintype A] [Fintype R]

include P in
lemma sides : Fintype.card A = 3*Fintype.card R := by
  simpa [Color,mul_comm] using Fintype.card_congr P.face

lemma core_card (A R : Type) [Fintype A] [Fintype R] :
    Fintype.card (Core A R) = 3*Fintype.card A + 5*Fintype.card R := by
  rw [← Fintype.card_congr (Core.proxyTypeEquiv A R)]; simp [Color]; ring

theorem size : Fintype.card P.V =
    (if P.cubic then 30 else 18)*Fintype.card R + (if P.cubic then 2 else 1)*(∑ j, P.extra j) := by
  rw [Fintype.card_sum,core_card,Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Fintype.card_fin,n,pad]
  cases hc : P.cubic <;> simp [sum_add_distrib,← mul_sum,P.sides] <;> ring

end LPPCP.Graphic.Network
