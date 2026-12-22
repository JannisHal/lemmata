module

public import Lemmata.TspBounds.Hamilton.Frame

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The three contributions to canonical degrees. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)
variable {I V : Type}

def contactLoad (r x : Bits) (o : Bool) (k : Fin 12) :=
  ∑ c, (bit x c).toNat * mark k (side c (bit r c ^^ o))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma contacts (r x y : Bits) (k : Fin 12) :
    contactLoad r x false k + contactLoad r y true k =
    (external (plugs r x y) k).toNat := by
  revert r x y k
  decide +kernel

lemma bit_gather (z : Cube (Port I)) (i : I) (c : Fin 3) :
    bit (gather z i) c = z (i,c) := by fin_cases c <;> rfl

namespace Network
variable [Fintype I] [DecidableEq I] (P : Network I V) (b : Cube I)

lemma contact_deg (z : Cube (Port I)) (o : Bool) (i : I) (k : Fin 12) :
    ∑ p, (z p).toNat * mark (i,k) (P.contact b p o) =
      contactLoad (P.flips b i) (gather z i) o k := by
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp [contactLoad,contact,mark,bit_gather]
  · intro j _ hj
    simp [mark,contact,hj.symm]
  · simp

lemma wires_deg (z : Cube (Port I)) (i : I) (k : Fin 12) :
    (P.wires b).deg (fun p => (z p).toNat) (i,k) = (external (P.pattern b z i) k).toNat := by
  simp only [deg,inc,mul_add,sum_add_distrib,wires]
  rw [← Equiv.sum_comp P.next (fun p => (z p).toNat * mark (i,k)
    (P.contact b (P.next.symm p) true))]
  simp only [Equiv.symm_apply_apply]
  rw [P.contact_deg b z false i k]
  exact (congrArg (_ + ·) (P.contact_deg b (z ∘ P.next) true i k)).trans (contacts _ _ _ _)

def read (r : Cube (Rail I)) (z : Cube (Port I)) (t : Cube (Tie I)) : Short I → ℕ :=
  Sum.elim (Sum.elim (fun p => (r p).toNat) (fun p => (z p).toNat)) (fun p => (t p).toNat)

def localDeg (r : Fin 9 → Bool) (m : Mask) (t : Fin 6 → Bool) (k : Fin 12) :=
  railLoad (fun j => (r j).toNat) k + (external m k).toNat + (t (atTie k)).toNat

lemma degree (σ : Equiv.Perm I) (r : Cube (Rail I)) (z : Cube (Port I)) (t : Cube (Tie I))
    (i : I) (k : Fin 12) :
    (P.core b σ).deg (read r z t) (i,k) =
      railLoad (fun j => (r (i,j)).toNat) k + (external (P.pattern b z i) k).toNat +
      (t (if k = 1 then σ i else i,atTie k)).toNat := by
  rw [core,frame,deg_join,deg_join]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (rails_deg (fun p => (r p).toNat) i k)
    (P.wires_deg b z i k)) (ties_deg σ (fun p => (t p).toNat) i k)

lemma unshifted (σ : Equiv.Perm I) (r : Cube (Rail I)) (z : Cube (Port I)) (t : Cube (Tie I))
    (i : I) (hi : σ i = i) (k : Fin 12) :
    (P.core b σ).deg (read r z t) (i,k) =
      localDeg (fun j => r (i,j)) (P.pattern b z i) (fun h => t (i,h)) k := by
  rw [P.degree,hi,ite_self]
  rfl

lemma three (σ : Equiv.Perm I) (v : Core I) : (P.core b σ).deg (fun _ => 1) v = 3 := by
  obtain ⟨i,k⟩ := v
  have hh := P.degree b σ (fun _ => true) (fun _ => true) (fun _ => true) i k
  have he : read (I := I) (fun _ => true) (fun _ => true) (fun _ => true) = fun _ => 1 := by
    funext p; rcases p with (p|p)|p <;> rfl
  rw [he] at hh
  rw [hh]
  have hm : P.pattern b (fun _ => true) i = ((true,true),(true,true),(true,true)) :=
    (by decide +kernel : ∀ r : Bits, plugs r (true,true,true) (true,true,true) =
      ((true,true),(true,true),(true,true))) (P.flips b i)
  rw [hm]
  fin_cases k <;> rfl

end Network
end Hamilton
