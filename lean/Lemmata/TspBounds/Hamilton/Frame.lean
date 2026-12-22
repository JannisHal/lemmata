module

public import Lemmata.TspBounds.Hamilton.Network
public import Lemmata.TspBounds.Hamilton.Compress
public import Lemmata.TspBounds.Common.Factor
public import Lemmata.TspBounds.Common.Expand

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Edges in canonical coordinates. A permutation of rows determines
the left ends of the markable ties. The wire is indexed by the port
where it arrives, so the two ends seen at p are p and next p. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)

abbrev Core (I : Type) := I × Fin 12
abbrev Tie (I : Type) := I × Fin 6
abbrev Rail (I : Type) := I × Fin 9
abbrev Plain (I : Type) := Rail I ⊕ Port I
abbrev Short (I : Type) := Plain I ⊕ Tie I
abbrev City {I : Type} (s : Tie I → Strip) := Bundle.Town s (Core I)
abbrev Route {I : Type} (s : Tie I → Strip) := Bundle.Edge s (Plain I)

def side (c : Fin 3) (z : Bool) : Fin 12 :=
  match c.val with
  | 0 => if z then 2 else 0
  | 1 => if z then 5 else 3
  | _ => if z then 11 else 6

def bit (u : Bits) (c : Fin 3) : Bool :=
  match c.val with | 0 => u.1 | 1 => u.2.1 | _ => u.2.2

lemma side_injective (c d : Fin 3) (z w : Bool) :
    side c z = side d w ↔ c = d ∧ z = w := by
  revert c d z w
  decide +kernel

variable {I V : Type}

def rails (I : Type) : Road (Core I) (Rail I) :=
  ⟨fun p => (p.1,start p.2),fun p => (p.1,start p.2 + 1)⟩

def shift (σ : Equiv.Perm I) : Equiv.Perm (Tie I) where
  toFun p := (if p.2 = 1 then σ p.1 else p.1,p.2)
  invFun p := (if p.2 = 1 then σ.symm p.1 else p.1,p.2)
  left_inv p := by rcases p with ⟨i,c⟩; by_cases h : c = 1 <;> simp [h]
  right_inv p := by rcases p with ⟨i,c⟩; by_cases h : c = 1 <;> simp [h]

def ties (σ : Equiv.Perm I) : Road (Core I) (Tie I) :=
  ⟨fun h => (((shift σ).symm h).1,left h.2),fun h => (h.1,right h.2)⟩

namespace Network
variable (P : Network I V) (b : Cube I)

def contact (p : Port I) (outgoing : Bool) : Core I :=
  (p.1,side p.2 (bit (P.flips b p.1) p.2 ^^ outgoing))

def wires : Road (Core I) (Port I) :=
  ⟨fun p => P.contact b p false,fun p => P.contact b (P.next.symm p) true⟩
def frame := (rails I).join (P.wires b)
def core (σ : Equiv.Perm I) := (P.frame b).join (ties σ)
def road (σ : Equiv.Perm I) (s : Tie I → Strip) := Bundle.bundle s (P.frame b) (ties σ)

lemma contact_inj {p q : Port I} {x y : Bool} (h : P.contact b p x = P.contact b q y) :
    p = q ∧ x = y := by
  rcases p with ⟨i,c⟩
  rcases q with ⟨j,d⟩
  simp only [contact,Prod.mk.injEq,side_injective] at h
  obtain ⟨rfl,rfl,he⟩ := h
  exact ⟨rfl,by cases bit (P.flips b i) c <;> simp_all⟩

end Network

variable [DecidableEq I] [Fintype I]

lemma at_row {n : ℕ} (u : I × Fin n → ℕ) (g : Fin n → Fin 12) (i : I) (k : Fin 12) :
    ∑ p, u p * mark (i,k) (p.1,g p.2) = ∑ c, u (i,c) * mark k (g c) := by
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp [mark]
  · intro j _ hj
    simp [mark,hj.symm]
  · simp

lemma ties_deg (σ : Equiv.Perm I) (u : Tie I → ℕ) (i : I) (k : Fin 12) :
    (ties σ).deg u (i,k) = u (if k = 1 then σ i else i,atTie k) := by
  simp only [deg,inc,mul_add,sum_add_distrib,ties]
  rw [← Equiv.sum_comp (shift σ) (fun h => u h * mark (i,k) (((shift σ).symm h).1,left h.2))]
  simp only [Equiv.symm_apply_apply]
  rw [at_row u right i k]
  have he : ∑ h, u (shift σ h) * mark (i,k) (h.1,left (shift σ h).2) =
      ∑ c, u (shift σ (i,c)) * mark k (left c) :=
    at_row (u ∘ shift σ) left i k
  rw [he]
  fin_cases k <;> simp [Fin.sum_univ_succ,shift,atTie,left,right,mark]

def railLoad (u : Fin 9 → ℕ) (k : Fin 12) :=
  u (atRail k) + match k.val with
    | 1 => u 1 | 4 => u 3 | 7 => u 5 | 8 => u 6 | 9 => u 7 | 10 => u 8 | _ => 0

lemma rails_deg (u : Rail I → ℕ) (i : I) (k : Fin 12) :
    (rails I).deg u (i,k) = railLoad (fun j => u (i,j)) k := by
  simp only [deg,inc,mul_add,sum_add_distrib,rails]
  rw [at_row u start i k,at_row u (fun c => start c + 1) i k]
  fin_cases k <;> simp [Fin.sum_univ_succ,railLoad,atRail,start,mark]
    <;> try omega

end Hamilton
