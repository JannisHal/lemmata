module

public import Lemmata.BoundedIndependence.LPPCP.Applications.Patterns

/-! Cloud replacement preserves the **number** of failures on every honest
encoding. Majority decoding never increases that number. This is the reason
expander consistency can be used after, not inside, the LP amplifier. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Conflict.Host
variable {X J V U P : Type} [Fintype U] [Fintype P]

structure Cloud (D : Host X J V) (U P : Type) [Fintype U] [Fintype P] where
  copy : J × Fin 3 ↪ U
  owner : U → V
  owns : ∀ j k, owner (copy (j,k)) = D.addr j k
  rot : (U × P) ≃ (U × P)
  same : ∀ e, owner (rot e).1 = owner e.1
  round : ∀ z : U → Bool, ∃ y : V → Bool,
    (univ.filter (fun v => z v ≠ y (owner v))).card ≤
      (univ.filter (fun e : U × P => z e.1 ≠ z (rot e).1)).card

namespace Cloud
variable {D : Host X J V} (C : D.Cloud U P)

abbrev More (J U P : Type) := J ⊕ U × P
abbrev Slots (P : Type) := Unit ⊕ P × Fin 3

def split : Host X (More J U P) U where
  addr j k := match j with
    | .inl i => C.copy (i,k)
    | .inr e => if k = 1 then (C.rot e).1 else e.1
  fail x j z := match j with
    | .inl i => D.fail x i z
    | .inr _ => z 0 ^^ z 1

variable [Nonempty P]

def primary (v : U) : More J U P × Fin 3 :=
  if h : ∃ t, C.copy t = v then (.inl h.choose.1,h.choose.2)
  else (.inr (v,Classical.arbitrary P),0)

lemma primary_copy (j : J) (k : Fin 3) : C.primary (C.copy (j,k)) = (.inl j,k) := by
  have h : ∃ t, C.copy t = C.copy (j,k) := ⟨_,rfl⟩
  rw [primary,dite_eq_left h,C.copy.injective h.choose_spec]

def get (v : U) : Slots P → More J U P × Fin 3
  | .inl _ => C.primary v
  | .inr (p,k) => if k = 1 then (.inr (C.rot.symm (v,p)),k) else (.inr (v,p),k)

def ports : C.split.Ports (Slots P) where
  get := C.get
  sound := by
    rintro v (_|⟨p,k⟩)
    · rw [get,primary]; split
      · next h => exact h.choose_spec
      · rfl
    · by_cases hk : k = 1 <;> simp [split,get,hk]
  complete := by
    rintro (j|e) k
    · exact ⟨.inl (),C.primary_copy j k⟩
    · by_cases hk : k = 1
      · exact ⟨.inr ((C.rot e).2,k),by simp [split,get,hk]⟩
      · exact ⟨.inr (e.2,k),by simp [split,get,hk]⟩

variable [Fintype J]
omit [Nonempty P] in
lemma honest (x : X) (y : V → Bool) : C.split.errors x (y ∘ C.owner) =
    (D.errors x y).map (Function.Embedding.inl) := by
  ext j; cases j with
  | inl i =>
    have he : C.split.view (y ∘ C.owner) (.inl i) = D.view y i := by funext k; simp [view,split,C.owns]
    rw [errors,mem_filter,he]; simp [errors,split]
  | inr e => simp [errors,view,split,C.same]

omit [Nonempty P] in
lemma decode (z : U → Bool) : ∃ y, ∀ x, (D.errors x y).card ≤ (C.split.errors x z).card := by
  obtain ⟨y,hy⟩ := C.round z
  refine ⟨y,fun x => ?_⟩
  let A := univ.filter (fun j => D.fail x j (C.split.view z (.inl j)))
  let B := univ.filter (fun e : U × P => z e.1 ≠ z (C.rot e).1)
  let F := univ.filter (fun v => z v ≠ y (C.owner v))
  let M := univ.filter (fun t : J × Fin 3 => C.copy t ∈ F)
  have he : C.split.errors x z = A.disjSum B := by
    ext j; cases j with
    | inl i => rw [errors,mem_filter,inl_mem_disjSum]; unfold A; rw [mem_filter]; simp [split]
    | inr e => simp [errors,B,view,split,show ∀ a b : Bool, (a ^^ b) = true ↔ a ≠ b by decide]
  have hM : M.card ≤ F.card := by
    rw [← card_map (f := C.copy)]
    apply card_le_card; intro t ht; obtain ⟨s,hs,rfl⟩ := mem_map.mp ht; exact (mem_filter.mp hs).2
  have hu : D.errors x y ⊆ A ∪ M.image Prod.fst := by
    intro j hj; apply mem_union.mpr; by_cases ha : j ∈ A
    · exact .inl ha
    right; by_contra hn
    have hv : C.split.view z (.inl j) = D.view y j := by
      funext k
      have hm : (j,k) ∉ M := fun h => hn (mem_image.mpr ⟨_,h,rfl⟩)
      simpa [M,F,C.owns,view,split] using hm
    exact ha (mem_filter.mpr ⟨mem_univ _,hv.symm ▸ (mem_filter.mp hj).2⟩)
  rw [he,card_disjSum]
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (hM.trans hy)) _))
end Cloud

open OAI.UniqueGamesTheorem.Foundations.PCP DegreeReplacement
variable [Fintype J] [Fintype V] (D : Host X J V)

/-- The incidence list is the outgoing dart set, with trivial self-pairing.
All real comparisons will be *inside* the clouds of these darts. -/
def occurrences : ConstraintGraph V (J × Fin 3) Bool where
  tail e := D.addr e.1 e.2
  reverse := Equiv.refl _
  reverse_involutive _ := rfl
  accepts _ _ _ := true
  reverse_accepts _ _ _ := rfl

abbrev Cells := Regularization.Vertex D.occurrences
abbrev Pad := paddedGraph D.occurrences (CloudPadding.dummy D.occurrences)

def expand : D.Cloud D.Cells ExpanderFamily.Port where
  copy := Function.Embedding.inl
  owner := D.Pad.tail
  owns _ _ := rfl
  rot := innerRotation D.Pad (Regularization.cloudGraph D.occurrences)
  same e := innerRotation_tail _ _ e.1 e.2
  round z := by
    let H := Regularization.cloudGraph D.occurrences
    have h := CloudRounding.rounded_mismatch_expansion D.Pad H z 2 (by
      intro v S hS; exact_mod_cast Regularization.cloud_expansion D.occurrences v S hS)
    have h' : 2 * (CloudRounding.mismatchSet D.Pad z (CloudRounding.roundLabels D.Pad z)).card ≤
        (CloudRounding.innerDisagreementSet D.Pad H z).card := by exact_mod_cast h
    exact ⟨CloudRounding.roundLabels D.Pad z,le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) h'⟩

lemma cell_bound : Fintype.card D.Cells ≤ ExpanderFamily.growth * (Fintype.card J * 3) := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using Regularization.vertex_count_le D.occurrences

end LPPCP.Conflict.Host
