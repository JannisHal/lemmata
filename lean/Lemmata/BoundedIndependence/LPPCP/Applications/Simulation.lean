module

public import Lemmata.BoundedIndependence.LPPCP.Applications.Cloud

/-! Objective-independent linear-size (1,2)-TSP simulation for arbitrary
Boolean three-query failure predicates. No bounded-degree hypothesis. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

namespace LPPCP.Conflict.Host
open TSP
variable {X J V U P : Type} [Fintype J] [Fintype U] [Fintype P]

def LinearSize (B k : ℕ) : Prop :=
  ∀ (X J V : Type) [Fintype J] [Nonempty J] [Fintype V] (D : Host X J V) (b : ℝ),
    (∀ x y, b ≤ ((D.errors x y).card:ℝ)) →
    ∃ N : ℕ, Fintype.card J ≤ N ∧ N ≤ B*Fintype.card J ∧
      Simulates (Fin N) (fun x y => ((D.errors x y).card:ℝ)) (N + b/(k:ℝ))

namespace Cloud
variable {D : Host X J V} (C : D.Cloud U P)

abbrev Cities (J U P : Type) := City (Ports.Town U (Slots P) (More J U P))

def budget (p g : ℕ) := 3 * (3*g*(2+32*(1+p*3))+16*(1+3*g*p))

lemma cardinal : Fintype.card (Cities J U P) =
    3 * (Fintype.card U*(2+32*(1+Fintype.card P*3)) +
      16*(Fintype.card J+Fintype.card U*Fintype.card P)) := by
  rw [Fintype.card_prod,Ports.town_card]; simp [More,Slots]; ring

lemma bounds {g : ℕ} (h : Fintype.card U ≤ g*(Fintype.card J*3)) :
    Fintype.card J ≤ Fintype.card (Cities J U P) ∧
      Fintype.card (Cities J U P) ≤ budget (Fintype.card P) g * Fintype.card J := by
  rw [cardinal]; constructor
  · omega
  · calc
      _ ≤ 3 * (g*(Fintype.card J*3)*(2+32*(1+Fintype.card P*3)) +
          16*(Fintype.card J+g*(Fintype.card J*3)*Fintype.card P)) := by gcongr
      _ = _ := by unfold budget; ring

variable [Nonempty P] [Nonempty J]
include C in
theorem simulate {b : ℝ} (h : ∀ x y, b ≤ ((D.errors x y).card:ℝ)) :
    Simulates (Fin (Fintype.card (Cities J U P))) (fun x y => ((D.errors x y).card:ℝ))
      (Fintype.card (Cities J U P) + b/((2*Fintype.card (Slots P) : ℕ):ℝ)) := by
  have hs (x : X) (z : U → Bool) : b ≤ ((C.split.errors x z).card:ℝ) := by
    obtain ⟨y,hy⟩ := C.decode z
    exact (h x y).trans (by exact_mod_cast hy x)
  obtain ⟨f,hf,he⟩ := (C.ports.simulates hs).rename (Fintype.equivFin _)
  push_cast
  refine ⟨f,hf,?_⟩
  intro y
  obtain ⟨T,z,ht⟩ := he (y ∘ C.owner)
  exact ⟨T,z,fun x => by simpa only [C.honest,Finset.card_map] using ht x⟩
end Cloud

open OAI.UniqueGamesTheorem.Foundations.PCP

theorem linear_size : ∃ B k : ℕ, 0 < B ∧ 0 < k ∧ LinearSize B k := by
  let P := ExpanderFamily.Port
  have : Nonempty P := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 8) ExpanderFamily.port_degree_ge_eight)
  refine ⟨Cloud.budget (Fintype.card P) ExpanderFamily.growth,2*Fintype.card (Cloud.Slots P),?_,?_,?_⟩
  · unfold Cloud.budget; positivity
  · positivity
  intro X J V _ _ _ D b hb
  obtain ⟨hl,hu⟩ := Cloud.bounds (P := P) D.cell_bound
  exact ⟨_,hl,hu,D.expand.simulate hb⟩

end LPPCP.Conflict.Host
