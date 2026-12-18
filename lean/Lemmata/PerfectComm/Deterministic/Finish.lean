module

public import Lemmata.PerfectComm.Deterministic.Recursion

@[expose] public section

/-! Terminating a tree with two messages. Bob names all survivors of
his private input in the union of the complement list. On the resulting
domain every clique has at most 2m members. Alice can now leave a clique.
This convention gives a particularly simple terminal linear system. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Finish
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)

variable {α : Type} {G F : SimpleGraph α} {l : Logbook α} {f : Bool}
  {U W V T : Finset α} {m a e t L : ℕ}

def touched (l : Logbook α) (f : Bool) : Finset α := (lane l f).biUnion id

def End (G : SimpleGraph α) (U : Finset α) (_ : Unit) := G.IsClique (U : Set α)

def white (_ : α) := (1:ℝ)

theorem white_nn : NN (white (α:=α)) := fun _ => zero_le_one

theorem white_mass (U : Finset α) : Weighted.mass white U = U.card := by simp [Weighted.mass,white]

theorem tiny (cap : V.card < 2^L) (le : L ≤ e) : Weighted.mass white V / 2^e < 1 := by
  rw [white_mass,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast cap.trans_le (Nat.pow_le_pow_right (by decide) le)

theorem stable (sp : Sparse F white T (Weighted.mass white V / 2^e)) (cap : V.card < 2^L) (le : L ≤ e) :
    F.IsIndepSet (T : Set α) := by
  intro x hx y hy _ xy
  have sm := (sp _ hx).trans_lt (tiny cap le)
  have ys : {y} ⊆ nbr F T x := singleton_subset_iff.mpr (mem_nbr.mpr ⟨hy,xy⟩)
  have lb := (white_nn.mono ys).trans_lt sm
  simp [white_mass] at lb

theorem covered (h : Stage G white V m a t e U l) (cap : V.card < 2^L) (le : L ≤ t) :
    U ⊆ touched l true ∪ touched l false := by
  intro x hx
  have pos : 0 < freq l x := by
    by_contra! no
    have low := (single_le_sum (f:=damp white a l) (s:=U)
      (fun y _ => damp_nn white_nn a l y) hx).trans_lt (h.total.trans_lt (tiny cap le))
    simp [damp,white,show freq l x = 0 by omega] at low
  have seen (f : Bool) (hh : 0 < hits f x l) : x ∈ touched l f := by
    obtain ⟨T,tl,xt⟩ := lane_hits hh
    exact mem_biUnion.mpr ⟨T,tl,xt⟩
  apply mem_union.mpr
  unfold freq at pos
  by_cases hh : 0 < hits true x l
  · exact .inl (seen _ hh)
  · exact .inr (seen _ (by omega))

theorem limited (h : Stage G white V m a t e U l) (cap : V.card < 2^L) (le : L ≤ e)
    (f : Bool) (K : Finset α) (cl : (color G f).IsClique (K : Set α)) :
    (K ∩ touched l f).card ≤ m := by
  let I := lane l f
  have sub : K ∩ touched l f ⊆ I.biUnion fun T => K ∩ T := by
    intro x hx
    obtain ⟨xk,xt⟩ := mem_inter.mp hx
    obtain ⟨T,ti,m⟩ := mem_biUnion.mp xt
    exact mem_biUnion.mpr ⟨T,ti,mem_inter.mpr ⟨xk,m⟩⟩
  have each (T) (ht : T ∈ I) : (K ∩ T).card ≤ 1 :=
    Hit.atMostOne cl (stable (h.log f T (lane_mem.mp ht)) cap le)
  apply (card_le_card sub).trans
  exact (card_flat each).trans (by rw [mul_one]; exact (lane_size l f).trans (h.len f))

variable [Labels α]

def finish (G : SimpleGraph α) (m : ℕ) (U : Finset α) (l : Logbook α) : Tree α Unit :=
  (Tree.send U false (choices U m) (fun B => (U ∩ touched l false) \ B)).bind fun W _ =>
    let C := (choices W (2*m)).filter (fun T : Finset α => G.IsClique (T : Set α))
    (Tree.send W true C (fun T => W \ T)).bind fun Y _ => .done Y ()

theorem end_ok (h : Stage G white V m a t e U l) (cap : V.card < 2^L)
    (pl : 0 < L) (pm : 0 < m) (uv : U ⊆ V) (tl : L ≤ t) (el : L ≤ e) :
    Checked G U (m*L+2*m*L) (finish G m U l) (End G) := by
  have short (W : Finset α) (wv : W ⊆ V) (b : ℕ) : (choices W b).card ≤ 2^(b*L) := by
    apply (choices_size ..).trans
    rw [mul_comm b L,pow_mul]
    exact Nat.pow_le_pow_left (by have := card_le_card wv; omega) _
  let drop (B : Finset α) := (U ∩ touched l false) \ B
  have bob : Checked G U (m*L) (Tree.send U false (choices U m) drop) fun W B =>
      B.card ≤ m ∧ W ⊆ touched l true ∪ B := by
    refine Checked.send (by positivity) (short U uv _) ?_ ?_
    · intro K cl
      let S := K ∩ touched l false
      let B := U ∩ S
      have small : B.card ≤ m :=
        (card_le_card inter_subset_right).trans (limited h cap el false K cl)
      -- The exclusion is restricted to U, so these names suffice.
      exact ⟨B,mem_choices.mpr ⟨inter_subset_left,small⟩,by
        apply disjoint_left.mpr
        intro x hx out
        obtain ⟨xs,notin⟩ := mem_sdiff.mp out
        exact notin (mem_inter.mpr ⟨(mem_inter.mp xs).1,mem_inter.mpr ⟨hx,(mem_inter.mp xs).2⟩⟩)⟩
    · intro B hb
      refine ⟨(mem_choices.mp hb).2,?_⟩
      intro x hx
      obtain ⟨xu,out⟩ := mem_sdiff.mp hx
      rcases mem_union.mp (covered h cap tl xu) with left | right
      · exact mem_union.mpr (.inl left)
      · exact mem_union.mpr (.inr (by_contra (fun bad =>
          out (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xu,right⟩,bad⟩))))
  apply bob.bind
  intro W wu B state
  let C := (choices W (2*m)).filter (fun T : Finset α => G.IsClique (T : Set α))
  have alice : Checked G W (2*m*L) (Tree.send W true C (fun T => W \ T))
      (fun Y _ => G.IsClique (Y : Set α)) := by
    have size : C.card ≤ 2^(2*m*L) :=
      (card_le_card (filter_subset ..)).trans (short _ (wu.trans uv) _)
    refine Checked.send (by positivity) size ?_ ?_
    · intro K cl
      let T := K ∩ W
      have tcl : G.IsClique (T : Set α) :=
        fun _ hx _ hy ne => cl (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
      have sub : T ⊆ (K ∩ touched l true) ∪ B := by
        intro x hx
        obtain ⟨xk,xw⟩ := mem_inter.mp hx
        rcases mem_union.mp (state.2 xw) with xt | xb
        · exact mem_union.mpr (.inl (mem_inter.mpr ⟨xk,xt⟩))
        · exact mem_union.mpr (.inr xb)
      have small : T.card ≤ 2*m := (card_le_card sub).trans ((card_union_le ..).trans
        ((Nat.add_le_add (limited h cap el true K cl) state.1).trans_eq (two_mul _).symm))
      refine ⟨T,mem_filter.mpr ⟨mem_choices.mpr ⟨inter_subset_right,small⟩,tcl⟩,?_⟩
      exact disjoint_left.mpr fun x hx out => (mem_sdiff.mp out).2
        (mem_inter.mpr ⟨hx,(mem_sdiff.mp out).1⟩)
    · intro T ht
      have sub : W \ (W \ T) ⊆ T := fun x hx => by_contra (fun no => (mem_sdiff.mp hx).2
        (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩))
      exact fun _ hx _ hy => (mem_filter.mp ht).2 (sub hx) (sub hy)
  exact alice.thenDo (n:=0) le_rfl (fun _ _ _ cl => .done cl)

end Lemmata.PerfectComm.StabGen.Finish
