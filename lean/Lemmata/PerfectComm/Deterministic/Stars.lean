module

public import Lemmata.PerfectComm.Deterministic.High

@[expose] public section

/-! A table entry covers hot survivors by at most twelve open
neighborhoods and a small error. A hot singleton can always be covered
by a neighbor in the input set, independently of the singleton's mass. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.High
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {q : ℝ} {V S : Finset α}

def missed (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) (S D : Finset α) :=
  (S ∩ hot G w V q) \ shadow G V D

theorem single_star (nn : NN w) (pq : 0 < q) (pc : Piece G w V q S) :
    ∃ D ⊆ V, D.card ≤ 1 ∧ Weighted.mass w (missed G w V q S D) ≤ 2*q := by
  have covered (x : α) (xv : x ∈ V) (sub : S ∩ hot G w V q ⊆ nbr G V x) :
      ∃ D ⊆ V, D.card ≤ 1 ∧ Weighted.mass w (missed G w V q S D) ≤ 2*q := by
    refine ⟨{x},singleton_subset_iff.mpr xv,by simp,?_⟩
    have eq : missed G w V q S {x} = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      intro y hy
      obtain ⟨yv,xy⟩ := mem_nbr.mp (sub hy)
      exact mem_shadow.mpr ⟨yv,x,mem_singleton_self _,xy⟩
    rw [eq,Weighted.mass,sum_empty]
    positivity
  obtain ⟨sv,tiny | cheap | ⟨v,vv,sub⟩⟩ := pc
  · by_cases ne : (S ∩ hot G w V q).Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨xs,xh⟩ := mem_inter.mp hx
      obtain ⟨y,yv,xy⟩ := pos_nbr (pq.trans (mem_filter.mp xh).2)
      apply covered y yv
      intro z hz
      have zx := card_le_one.mp tiny z (mem_inter.mp hz).1 x xs
      exact mem_nbr.mpr ⟨sv (mem_inter.mp hz).1,zx.symm ▸ xy.symm⟩
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      simp only [missed,not_nonempty_iff_eq_empty.mp ne,empty_sdiff,Weighted.mass,sum_empty]
      positivity
  · exact ⟨∅,empty_subset _,by simp,
      (nn.mono (sdiff_subset.trans inter_subset_left)).trans cheap⟩
  · exact covered v vv (inter_subset_left.trans sub)

theorem stars (nn : NN w) (pq : 0 < q) (pc : Pack (Piece G w V q) 12 S) :
    ∃ D ⊆ V, D.card ≤ 12 ∧ Weighted.mass w (missed G w V q S D) ≤ 24*q := by
  obtain ⟨L,sl,ok,rfl⟩ := pc
  suffices hh : ∃ D ⊆ V, D.card ≤ L.card ∧
      Weighted.mass w (missed G w V q (L.biUnion id) D) ≤ L.card * (2*q) by
    obtain ⟨D,dv,ds,bd⟩ := hh
    have sr : (L.card:ℝ) ≤ 12 := by exact_mod_cast sl
    exact ⟨D,dv,ds.trans sl,bd.trans (by nlinarith only [sr,pq])⟩
  clear sl
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp [missed,Weighted.mass]⟩
  | @insert T L nt ih =>
    obtain ⟨D,dv,ds,bd⟩ := ih (fun U hu => ok U (mem_insert_of_mem hu))
    obtain ⟨E,ev,es,be⟩ := single_star nn pq (ok T (mem_insert_self ..))
    rw [card_insert_of_notMem nt,biUnion_insert]
    refine ⟨D ∪ E,union_subset dv ev,(card_union_le ..).trans (Nat.add_le_add ds es),?_⟩
    have sub : missed G w V q (T ∪ L.biUnion id) (D ∪ E) ⊆
        missed G w V q (L.biUnion id) D ∪ missed G w V q T E := by
      intro x hx
      simp only [missed,shadow_join,mem_sdiff,mem_inter,mem_union] at hx ⊢
      tauto
    push_cast
    exact (nn.cover sub).trans ((add_le_add bd be).trans_eq (by ring))

variable [Labels α]

def centers (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) (S : Finset α) :=
  minimize (choices V 12) (fun D => Weighted.mass w (missed G w V q S D)) ∅

theorem centers_ok (nn : NN w) (pq : 0 < q) (pc : Pack (Piece G w V q) 12 S) :
    let D := centers G w V q S
    D ⊆ V ∧ D.card ≤ 12 ∧ Weighted.mass w (missed G w V q S D) ≤ 24*q := by
  obtain ⟨C,cv,cs,bd⟩ := stars nn pq pc
  have h : C ∈ choices V 12 := mem_choices.mpr ⟨cv,cs⟩
  obtain ⟨m,le⟩ := minimize_spec (fun D => Weighted.mass w (missed G w V q S D)) ∅ ⟨C,h⟩
  exact ⟨(mem_choices.mp m).1,(mem_choices.mp m).2,(le C h).trans bd⟩

end Lemmata.PerfectComm.StabGen.High
