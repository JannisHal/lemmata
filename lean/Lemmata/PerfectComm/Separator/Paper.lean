module

public import Lemmata.PerfectComm.Separator.Greedy

/-! Statement-level forms of the label lemmas. The main proof uses their components. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
variable {V A : Type} [Finite V] {G : SimpleGraph V}

/-- The list may even contain unclean sets. `Realizes` requires representatives for
any available bits with singleton witnesses, hence in particular for the chosen bits
on clean tests. Vertices use open positive tests and closed negative tests. -/
theorem early_tests (hf : NoFive G) (hn : 2^20 ≤ Nat.card V)
    (L : Set (Set V)) (sz : L.ncard ≤ Nat.card V^4) :
    ∃ F : Set (Set V), 100*F.ncard ≤ 26*Nat.card V^12 ∧
      ∀ p : Input G, (∀ C ∈ F, ¬Sep p C) →
        Realizes p (tests G L) ∧ p.K ⊆ label p ∧ Disjoint p.S (label p) ∧ Clean G (label p) ∧
        ∀ x, (x ∈ label p → One p 1 (Cl G x)) ∧ (x ∉ label p → Zero p 1 (Cl G x)) := by
  refine ⟨early G (tests G L),early_size rfl hn sz,?_⟩
  intro p out
  have ok := realizes out
  obtain ⟨s,sq,sl⟩ := survey_of_ok hf (fun _ : Unit => p) (fun _ => L) (fun _ => ok)
    (fun i j ne => (ne (Subsingleton.elim _ _)).elim)
  have incl := s.kin ()
  have miss := s.sout ()
  have no := s.no ()
  rw [sq,sl] at incl miss no
  refine ⟨ok,incl,Set.disjoint_left.mpr (fun x => miss x),clean_of_ok hf _ ok,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨D,sub,bd,c⟩
    exact ⟨D,sub,bd,fun _ e => c ⟨e.1,fun a => e.2 (.inr a)⟩⟩
  · exact fun h => (no x h).2

/-- Together with `Survey.noChain` this gives the two antichains. -/
theorem Survey.compare (s : Survey G A) (hf : NoFive G) {i j : A} (ne : i ≠ j) :
    s.L i ≠ s.L j ∧ (s.L i ⊂ s.L j ↔ ¬s.e i j ∧ s.e j i) := by
  have diff : s.L i ≠ s.L j := fun eq => (s.forward ne eq.le).1 (s.forward ne.symm eq.ge).2
  exact ⟨diff,fun h => s.forward ne h.1,fun h =>
    (s.backward hf ne h.1 h.2).ssubset_of_ne diff⟩

end Lemmata.PerfectComm.Separator
