module

public import Lemmata.BoundedIndependence.LPPCP.Applications.Amplified
public import Lemmata.BoundedIndependence.LPPCP.TSP.Program
public import Lemmata.BoundedIndependence.LPPCP.TSP.Xor

/-! TSP from any bounded-occurrence three-query system. In contrast with
`TSP.Xor`, the predicate can be arbitrary, variables may repeat within a
scope, and the occurrence lists may repeat entries to fill unused slots. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Conflict.Host
variable {X J V L : Type} [Fintype J] (D : Host X J V)

def errors (x : X) (y : V → Bool) := univ.filter (fun j => D.fail x j (D.view y j))

lemma count (x : X) (y : V → Bool) :
    ((D.errors x y).card:ℝ) = ∑ j, val (D.fail x j (D.view y j)) := by
  rw [errors,card_eq_sum_ones,sum_filter]; simp [val]

lemma count_bad [Nonempty J] (x : X) (y : V → Bool) :
    ((D.errors x y).card:ℝ) = Fintype.card J * D.bad x y := by
  rw [count,bad,mul_div_cancel₀ _ (by positivity)]

structure Ports (D : Host X J V) (L : Type) where
  get : V → L → J × Fin 3
  sound : ∀ v i, D.addr (get v i).1 (get v i).2 = v
  complete : ∀ j k, ∃ i, get (D.addr j k) i = (j,k)

open TSP
namespace Ports
variable {D} [Fintype L] [Nonempty L] (P : D.Ports L)

abbrev Town (V L J : Type) := Node V (L × Cube 3) (J × Cube 3)

def layout : Layout V (L × Cube 3) (J × Cube 3) where
  order := Tour.someTour _
  first := Classical.arbitrary _
  test v i := ((P.get v i.1).1,i.2)
  bit v i := i.2 (P.get v i.1).2

def free (D : Host X J V) (x : X) (c : J × Cube 3) := D.fail x c.1 c.2 = false

omit [Fintype J] in
lemma present (y : V → Bool) (j : J) (p : Cube 3) :
    P.layout.present y (j,p) ↔ p = D.view y j := by
  constructor
  · intro h; funext k
    obtain ⟨i,hi⟩ := P.complete j k
    have he := h (D.addr j k) (i,p) (by simp [layout,hi])
    simpa [layout,hi,view] using he.symm
  · rintro rfl v ⟨i,q⟩ h
    change ((P.get v i).1,q) = (j,D.view y j) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact congrArg y (P.sound v i).symm

lemma payment (x : X) (y : V → Bool) :
    (∑ c, TSP.penalty (P.layout.present y c → free D x c)) = (D.errors x y).card := by
  rw [Fintype.sum_prod_type,errors,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl; intro j _
  rw [sum_eq_single_of_mem (D.view y j) (mem_univ _)]
  · simp only [P.present,free,forall_true_left]
    cases D.fail x j (D.view y j) <;> simp [TSP.penalty]
  · intro p _ hn; exact penalty_yes (fun hp => (hn ((P.present _ _ _).mp hp)).elim)

variable [Fintype V]

def footprint : Town V L J → Finset J
  | .inl (.inl (v,_)) => univ.image (fun i => (P.get v i).1)
  | .inl (.inr c) | .inr c => {c.1}

omit [Fintype J] [Fintype V] in
lemma footprint_card (u : Town V L J) : (P.footprint u).card ≤ Fintype.card L := by
  rcases u with (⟨v,j⟩|c)|c
  · exact card_image_le.trans (card_univ.le)
  · exact (card_singleton _).le.trans Fintype.card_pos
  · exact (card_singleton _).le.trans Fintype.card_pos

omit [Fintype V] in
lemma charge {x : X} (R : Routing (P.layout.allowed (free D x))) :
    (D.errors x (Layout.decode R)).card ≤ R.bad.card * Fintype.card L := by
  let y := Layout.decode R
  have hs : D.errors x y ⊆ R.bad.biUnion P.footprint := by
    intro j hj; by_contra hn
    have hc : Layout.extra (j,D.view y j) ∉ R.bad := by
      intro h; exact hn (mem_biUnion.mpr ⟨_,h,by simp [footprint]⟩)
    have hv (v : V) (i : L × Cube 3) (he : P.layout.test v i = (j,D.view y j)) : Layout.cleanVar R v := by
      intro u hu
      have he' : (P.get v i.1).1 = j := congrArg Prod.fst he
      exact hn (mem_biUnion.mpr ⟨_,hu,mem_image.mpr ⟨i.1,mem_univ _,he'⟩⟩)
    have hp : D.fail x j (D.view y j) = false := Layout.sound R hc hv ((P.present y j _).mpr rfl)
    exact Bool.false_ne_true (hp.symm.trans (mem_filter.mp hj).2)
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_card_nsmul R.bad
    (fun z => (P.footprint z).card) (Fintype.card L) (fun z _ => P.footprint_card z)))

omit [Nonempty L] in
lemma town_card : Fintype.card (Town V L J) = Fintype.card V*(2+32*Fintype.card L)+16*Fintype.card J := by
  simp [Town,Node,TSP.Base,Xor.site_card,Cube]; ring

variable [Nonempty J]

include P in
theorem simulates {b : ℝ} (hs : ∀ x y, b ≤ ((D.errors x y).card:ℝ)) :
    Simulates (City (Town V L J)) (fun x y => ((D.errors x y).card:ℝ))
      (Fintype.card (City (Town V L J)) + b/(2*Fintype.card L:ℝ)) := by
  have hJ : 0 < Fintype.card J := Fintype.card_pos
  have hl : 3 ≤ Fintype.card (Town V L J) := by rw [town_card]; omega
  refine ⟨fun x => metric (P.layout.allowed (free D x)),?_,?_⟩
  · intro x U
    obtain ⟨R,hR⟩ := Split.project (P.layout.allowed (free D x)) U hl
    change _ ≤ length (metric (P.layout.allowed (free D x))) U
    rw [metric,length_graph _ _ U (cities hl)]
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity),← mul_assoc]
    apply (hs x (Layout.decode R)).trans
    have hcard := (P.charge R).trans (Nat.mul_le_mul_right (Fintype.card L) hR)
    exact_mod_cast (by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hcard :
      (D.errors x (Layout.decode R)).card ≤ defects (cheap (P.layout.allowed (free D x))) U * 2 * Fintype.card L)
  · intro y
    obtain ⟨U,z,hU⟩ := P.layout.encode_metric y hl
    exact ⟨U,z,fun x => by simpa only [P.payment] using hU (free D x)⟩

end Ports
end LPPCP.Conflict.Host
