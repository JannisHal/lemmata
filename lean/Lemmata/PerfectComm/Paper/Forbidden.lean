module

public import Lemmata.PerfectComm.Paper.Prediction
public import Lemmata.PerfectComm.Comparison
public import Lemmata.PerfectComm.Paper.Halving

@[expose] public section

/-! The two forbidden-subgraph theorems with a common constant, and the
last consequence of Appendix D. For small inputs the halving protocol
removes the lower bound on the number of digits. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical Lemmata.PerfectComm Lemmata.PerfectComm.General
variable {α β : Type} [Fintype α] [Fintype β] {G : SimpleGraph α} {H : SimpleGraph β}
  {h q : ℕ}

theorem forbidden_uniform {H : SimpleGraph (Fin h)} (om : Omits G H) (hh : 2 ≤ h) :
    Can (game G) (generalBits h (Fintype.card α)) := by
  let L := digits (Fintype.card α)
  by_cases large : 20*h^3 ≤ Nat.log 2 L
  · exact forbidden_communication om hh large
  have cap : (univ : Finset α).card < 2^L := by rw [card_univ]; exact Schedule.digits_bound _
  apply (Halving.halve G cap cap).can.pad
  apply (Nat.le_div_iff_mul_le (Schedule.digits_ge_one L)).mpr
  have pl : 1 ≤ L := Schedule.digits_ge_one _
  have j : digits L ≤ 20*h^3 := by unfold digits; omega
  calc
    _ ≤ L*(3*L)*(20*h^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) j
    _ = 60*h^3*L^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

omit [Fintype α] in
lemma omits_labeled (free : ¬ Nonempty (H ↪g G)) :
    Omits G (H.comap (Fintype.equivFin β).symm) := by
  rintro ⟨f,inj,eq⟩
  let e := Fintype.equivFin β
  apply free
  exact ⟨{ toEmbedding := ⟨f ∘ e,inj.comp e.injective⟩
           map_rel_iff' := by
             intro x y
             change G.Adj (f (e x)) (f (e y)) ↔ H.Adj x y
             rw [← eq]
             simp [e] }⟩

/-- An induced copy is a graph embedding, so the forbidden graph may have
any finite vertex type. The bound holds even below the threshold J₀. -/
theorem forbidden_any (free : ¬ Nonempty (H ↪g G)) (hh : 2 ≤ Fintype.card β) :
    (let L := digits (Fintype.card α)
     Can (game G) (144 * Fintype.card β ^ 3 * L ^ 2 / digits L)) :=
  forbidden_uniform (omits_labeled free) hh

/-- If the budget in the last paragraph of Appendix D is insufficient,
every pattern up to the stated order occurs as an induced subgraph. -/
theorem induced_patterns (pq : 0 < q)
    (hard : ¬ Can (game G) ((Nat.log 2 (Fintype.card α))^2 / q))
    (H : SimpleGraph β) (hh : 2 ≤ Fintype.card β)
    (large : 576 * Fintype.card β ^ 3 * q ≤ Nat.log 2 (digits (Fintype.card α))) :
    Nonempty (H ↪g G) := by
  by_contra om
  exact omits_labeled om (General.universal_of_hard pq hh hard large _)

end Lemmata.PerfectComm.Paper
