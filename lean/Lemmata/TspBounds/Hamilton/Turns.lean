module

public import Lemmata.TspBounds.Hamilton.Network

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! No projection of walks is needed. A component switches the wire bit
twice at each turn and an even number of times on each cyclic list. -/
noncomputable section
namespace Hamilton.Network
open Finset TspCount FixedHost
open FixedHost.Rank (Cube)
open scoped BigOperators

variable {I V : Type} (P : Network I V)

structure Trace (S : Finset I) (z : Cube (Port I)) : Prop where
  live : ∃ p, z p = true
  turns : ∀ p, (z p ^^ z (P.next p)) = true ↔ p.1 ∈ S ∧ p.2 ≠ 2
  once : ∀ p, p.2 ≠ 2 → z p = true → z (P.next p) = false

variable {P} {S : Finset I} {z : Cube (Port I)}

lemma Trace.nonempty (h : P.Trace S z) : S.Nonempty := by
  obtain ⟨p,hp⟩ := h.live
  obtain ⟨q,hq,hc⟩ := P.hasTurn (P.name p)
  by_contra he
  have ha (u) : z (P.next u) = z u := by
    have hu := h.turns u
    have hn : u.1 ∉ S := fun hu => he ⟨_,hu⟩
    cases hx : z u <;> cases hy : z (P.next u) <;> simp_all
  have ht := (P.orbit (fun u => z u = true) (fun u => by rw [ha]) p q hq.symm).mp hp
  exact Bool.false_ne_true ((h.once q hc ht).symm.trans ((ha q).trans ht))

def ends (S : Finset I) := S ×ˢ ({0,1} : Finset (Fin 3))

lemma ends_mem (p : Port I) : p ∈ ends S ↔ p.1 ∈ S ∧ p.2 ≠ 2 := by
  rcases p with ⟨i,c⟩
  fin_cases c <;> simp [ends]

variable [Fintype I] [DecidableEq V]

lemma Trace.even (h : P.Trace S z) (v : V) :
    Even ((ends S).filter fun p => P.name p = v).card := by
  classical
  let R := univ.filter fun p => P.name p = v
  have he : parity R z = parity R (fun p => z (P.next p)) := by
    unfold parity
    have hh : (∑ p ∈ R, (z (P.next p)).toNat) = ∑ p ∈ R, (z p).toNat :=
      sum_equiv P.next (by simp [R,P.same]) (fun _ _ => rfl)
    rw [hh]
  have ho : parity R (fun p => z p ^^ z (P.next p)) = false := by
    rw [sum_xor,← he]; simp
  have hh : ((ends S).filter fun p => P.name p = v) = R.filter (fun p => p ∈ ends S) := by
    ext p; simp [R,and_comm]
  rw [Nat.even_iff,hh]
  have hc : (R.filter (fun p => p ∈ ends S)).card = ∑ p ∈ R, (z p ^^ z (P.next p)).toNat := by
    rw [card_filter]
    refine sum_congr rfl fun p _ => ?_
    simp only [ends_mem,← h.turns p]
    cases z p ^^ z (P.next p) <;> rfl
  rw [hc,← parity_nat,ho]; rfl

lemma Trace.dense (h : P.Trace S z) : Dense P.name S := by
  have hc : (ends S).card = 2*S.card := by simp [ends,mul_comm]
  refine ⟨ends S,fun p hp => mem_product.mpr ⟨((ends_mem p).mp hp).1,mem_univ _⟩,hc,?_⟩
  have hl : 2 * ((ends S).image P.name).card ≤ (ends S).card := by
    calc
      _ = ∑ _v ∈ (ends S).image P.name, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ (ends S).image P.name, ((ends S).filter fun p => P.name p = v).card := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨j,hj,hjv⟩ := mem_image.mp hv
        have hpos : 0 < ((ends S).filter fun p => P.name p = v).card :=
          card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hjv⟩⟩
        obtain ⟨a,ha⟩ := h.even v
        omega
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; apply card_filter_le
  omega

variable [Fintype V] [DecidableEq I] {J : Type} [Fintype J] {K : ℕ}

theorem count (S : J → Finset I) (z : J → Cube (Port I)) (h : ∀ j, P.Trace (S j) (z j))
    (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j) (hk : K ≤ Fintype.card V) :
    (K:ℝ)*Fintype.card J ≤ Fintype.card I + K*small P.name K :=
  count_dense _ S (fun j => (h j).nonempty) hd (fun j => (h j).dense) hk

end Hamilton.Network
