module

public import Lemmata.TspBounds.Diamond.Split

/-! Project any spanning Eulerian multigraph, not just a simple cycle or a
walk that crosses each diamond. A doubled middle edge cannot stand alone. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Diamond
open Finset SimpleGraph Lemmata.BoundedIndependence.FixedHost.Rank.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Stretch V}
  {z : Load P.City} {i : V}

private lemma full_neighbor {w : Load V} {a b c : V} (hab : deg w a = w a b)
    (hc : 0 < w a c) : c = b := by
  by_contra hn
  have hh := sum_le_sum_of_subset_of_nonneg (f := w a) (subset_univ ({c,b} : Finset V))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hn] at hh
  unfold deg at hab
  omega

private lemma not_isolated {w : Load V} (h : Euler G w) (a b c : V) (ha : c ≠ a) (hb : c ≠ b) :
    deg w a ≠ w a b ∨ deg w b ≠ w a b := by
  by_contra! hbad
  have hj := h.joined (fun v => v = a ∨ v = b) (by
    rintro u v hv (rfl|rfl)
    · exact .inr (full_neighbor hbad.1 hv)
    · exact .inl (full_neighbor (hbad.2.trans (h.sym _ _)) hv)) a c (.inl rfl)
  exact hj.elim ha hb

/-- The non-poles have even degree at least two each. If their mutual
edge carried both degrees in full, they would form a separate component. -/
lemma six (s : Plan G P) (h : Euler (P.graph G true) z) (hi : P.gap i = 3) :
    6 ≤ inside P z i := by
  let x := pt P hi
  have h01 : x 0 ≠ x 1 := fun e => absurd (congrArg (fun y : P.City => y.2.val) e)
    (show (0 : ℕ) ≠ 1 by decide)
  have h02 : x 0 ≠ x 2 := fun e => absurd (congrArg (fun y : P.City => y.2.val) e)
    (show (0 : ℕ) ≠ 2 by decide)
  have row (a : Fin 4) (ha : a.val ≠ 0) (hb : a.val ≠ 3) :
      deg z (x a) = z (x a) (x 0) + z (x a) (x 1) + z (x a) (x 2) + z (x a) (x 3) := by
    rw [row_split h.toLegal,exit_pair s (outer_legal h.toLegal) (x a) hi,
      ite_eq_right (show (x a).2.val ≠ 0 from ha),ite_eq_right (show (x a).2.val ≠ 3 from hb),
      add_zero,add_zero]
    exact inner_row z hi a
  have a := row 1 (by decide) (by decide)
  have b := row 2 (by decide) (by decide)
  rw [h.zero,h.sym (x 1) (x 0)] at a
  rw [h.zero,h.sym (x 2) (x 0),h.sym (x 2) (x 1)] at b
  have da := h.two _ _ h01.symm
  have db := h.two _ _ h02.symm
  have ea := h.even (x 1)
  have eb := h.even (x 2)
  have hc := not_isolated h _ _ _ h01 h02
  rw [inside_four h.toLegal hi]
  dsimp only [x] at a b da db ea eb hc
  omega

lemma project (s : Plan G P) (h : Euler (P.graph G true) z) : Euler G (outer P z) := by
  refine ⟨outer_legal h.toLegal,?_,?_⟩
  · intro Q st i j hq
    refine h.joined (fun x => Q x.1) ?_ (P.start i) (P.start j) hq
    intro x y he hx
    by_cases hn : x.1 = y.1
    · exact hn ▸ hx
    have ext := P.across (h.edge x y he) hn
    exact st _ _ (show 0 < outer P z x.1 y.1 by unfold outer; rwa [← ext.2.1,← ext.2.2]) hx
  · intro i
    have ev : Even (∑ a : Fin (P.gap i + 1), deg z ⟨i,a⟩) := by
      choose f hf using fun x => Nat.even_iff.mpr (h.even x)
      exact ⟨∑ a : Fin (P.gap i + 1), f ⟨i,a⟩,by simp only [hf,sum_add_distrib]⟩
    rw [Nat.even_iff,fibre h.toLegal] at ev
    rcases s.cases i with hi|hi
    · rw [inside_small h.toLegal hi] at ev; omega
    · rw [inside_four h.toLegal hi] at ev; omega

lemma payment (s : Plan G P) (h : Euler (P.graph G true) z) :
    6 * (twos G).card ≤ ∑ i, inside P z i := by
  calc
    _ = ∑ _i ∈ twos G, 6 := by simp [mul_comm]
    _ ≤ ∑ i ∈ twos G, inside P z i := sum_le_sum fun i hi => six s h (s.large i hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Contract a closed spanning walk and save three edges per diamond. -/
theorem contract (s : Plan G P) {x : P.City} (p : (P.graph G true).Walk x x) (hp : Spans p) :
    ∃ q : G.Walk x.1 x.1, Spans q ∧ q.length + 3 * (twos G).card ≤ p.length := by
  have h := of_walk p hp
  obtain ⟨q,hq,eq⟩ := to_walk (project s h) x.1
  have d := total h.toLegal
  have c := payment s h
  rw [walk_mass] at d
  exact ⟨q,hq,by omega⟩

end Lemmata.TspBounds.Diamond
