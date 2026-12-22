module

public import Lemmata.TspBounds.GraphStatement
public import Lemmata.TspBounds.Diamond.Walks

/-! A gap of three in the existing `Stretch` construction gives the path
0–1–2–3 with chords 0–2 and 1–3. The poles are 0 and 3. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Diamond
open Finset SimpleGraph Lemmata.BoundedIndependence.FixedHost.Rank.Graphic

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : Stretch V}

def twos (G : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter (fun i => DegreeAt G i 2)

lemma mem_twos (i : V) : i ∈ twos G ↔ DegreeAt G i 2 := by simp [twos]

/-- The extra unit on a diamond is needed only for even/even incidence.
Zero counts as even; two positive even multiplicities also qualify. -/
def extra (G : SimpleGraph V) (w : Load V) : ℕ := by
  classical
  exact ((twos G).filter (fun i => ∀ j, w i j % 2 = 0)).card

structure Plan (G : SimpleGraph V) (P : Stretch V) : Prop where
  fits : P.Fits G
  large : ∀ i ∈ twos G, P.gap i = 3
  small : ∀ i ∉ twos G, P.gap i = 0

lemma Plan.cases (h : Plan G P) (i) : P.gap i = 0 ∨ P.gap i = 3 :=
  (em (i ∈ twos G)).elim (fun hi => .inr (h.large i hi)) (fun hi => .inl (h.small i hi))

variable [DecidableEq V]

lemma plan (G : SimpleGraph V) : ∃ P, Plan G P := by
  classical
  have pairs (i : V) : ∃ x y, i ∈ twos G →
      x ≠ y ∧ ∀ j, G.Adj i j ↔ j = x ∨ j = y := by
    by_cases h : i ∈ twos G
    · obtain ⟨U,hu,ha⟩ := (mem_twos i).mp h
      obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hu
      exact ⟨x,y,fun _ => ⟨hne,fun j => by simpa using ha j⟩⟩
    exact ⟨i,i,fun h' => (h h').elim⟩
  choose l r hr using pairs
  let P : Stretch V := ⟨fun i => if i ∈ twos G then 3 else 0,l,r⟩
  have big (i) : 0 < P.gap i → i ∈ twos G := by by_cases hi : i ∈ twos G <;> simp [P,hi]
  exact ⟨P,⟨fun i hi => (hr i (big i hi)).1,fun i hi => (hr i (big i hi)).2⟩,
    fun i hi => by simp [P,hi],fun i hi => by simp [P,hi]⟩

omit [DecidableEq V] in
lemma Plan.size (h : Plan G P) : Fintype.card P.City = Fintype.card V + 3 * (twos G).card := by
  classical
  have eq (i) : P.gap i = if i ∈ twos G then 3 else 0 := by
    split
    · exact h.large i ‹_›
    · exact h.small i ‹_›
  rw [P.size]
  simp only [eq,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  omega

lemma Plan.cubic (h : Plan G P) (hg : ∀ i, DegreeAt G i 2 ∨ DegreeAt G i 3) :
    Cubic (P.graph G true) := by
  refine Stretch.cubic h.fits ?_ ?_
  · intro i hi
    exact ⟨2,le_rfl,by have := h.cases i; omega⟩
  intro i hi
  exact (hg i).resolve_left fun he => by have := h.large i ((mem_twos i).mpr he); omega

omit [Fintype V] [DecidableEq V] in
private lemma robust_of_no_bridge (hc : G.Connected) (h : ∀ e, ¬ G.IsBridge e) : Robust G := by
  intro q hq x y
  by_cases a : ∃ i j, G.Adj i j ∧ q i ≠ q j
  · obtain ⟨i,j,hij,hn⟩ := a
    have reach := hc.preconnected.connected_deleteEdges_of_not_isBridge (h s(i,j))
    refine propagate (reach x y) (Q := fun z => q x = q z) ?_ rfl
    intro u v huv hu
    obtain ⟨hadj,hne⟩ := deleteEdges_adj.mp huv
    exact hu.trans (by_contra fun hd => hne (Set.mem_singleton_iff.mpr (hq hadj hd hij hn)))
  refine propagate (hc x y) (Q := fun z => q x = q z) ?_ rfl
  exact fun u v huv hu => hu.trans (by_contra fun hd => a ⟨u,v,huv,hd⟩)

lemma Plan.no_bridge (h : Plan G P) (hc : G.Connected) (hb : ∀ e, ¬ G.IsBridge e) :
    ∀ e, ¬ (P.graph G true).IsBridge e :=
  (Stretch.robust h.fits (robust_of_no_bridge hc hb)).no_bridge

end Lemmata.TspBounds.Diamond
