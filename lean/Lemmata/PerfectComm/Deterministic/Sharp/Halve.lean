module

public import Lemmata.PerfectComm.Deterministic.Sharp.Seed

@[expose] public section

/-! A halving step that satisfies the public tree invariant on every
path. Both players get a turn, and the second always chooses from the
entire current set. The cost uses the shrinking local alphabet. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp.Halve
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (digits Perfect)

variable {α : Type} {G F : SimpleGraph α} {U V X Y D S : Finset α} {x : α}
    {f : Bool} {n L i k : ℕ}

def low (G : SimpleGraph α) (V : Finset α) :=
  V.filter fun x => 2 * (nbr G V x).card ≤ V.card

theorem flip (G : SimpleGraph α) (f : Bool) : color G (!f) = (color G f)ᶜ := by
  cases f <;> simp [color]

theorem high (outside : x ∈ V \ low G V) (sub : U ⊆ V) :
    2 * (nbr Gᶜ U x).card ≤ V.card := by
  obtain ⟨xv,xl⟩ := mem_sdiff.mp outside
  have large : V.card < 2 * (nbr G V x).card :=
    lt_of_not_ge (fun h => xl (mem_filter.mpr ⟨xv,h⟩))
  have dis : Disjoint (nbr G V x) (nbr Gᶜ U x) := disjoint_left.mpr
    fun _ e f => other (mem_nbr.mp f).2 (mem_nbr.mp e).2
  have size := card_le_card (union_subset (nbr_sub G V x) ((nbr_sub Gᶜ U x).trans sub))
  rw [card_union_of_disjoint dis] at size
  omega

def drop (F : SimpleGraph α) (V D S : Finset α) :=
  if S = ∅ then D else V \ (S ∪ shadow F V S)

theorem legal (F : SimpleGraph α) (V D K : Finset α) (cl : F.IsClique (K : Set α)) :
    ∃ S ∈ choices D 1, Disjoint K (drop F V D S) := by
  by_cases h : Disjoint K D
  · exact ⟨∅,by simp,by simpa [drop] using h⟩
  obtain ⟨x,xk,xd⟩ := not_disjoint_iff.mp h
  refine ⟨{x},by simp [xd],disjoint_left.mpr ?_⟩
  intro y yk yout
  rw [drop,ite_eq_right (singleton_ne_empty _)] at yout
  obtain ⟨yv,miss⟩ := mem_sdiff.mp yout
  apply miss
  by_cases xy : x = y
  · exact mem_union.mpr (.inl (mem_singleton.mpr xy.symm))
  exact mem_union.mpr (.inr (mem_shadow.mpr ⟨yv,x,mem_singleton_self _,cl xk yk xy⟩))

theorem reply (small : S.card ≤ 1) (cl : (color G (!f)).IsClique (X : Set α)) :
    ∃ b ∈ flags, Disjoint X (if b = true then S else shadow (color G f) V S) := by
  rw [flip] at cl
  by_cases dis : Disjoint X S
  · exact ⟨true,by simp [flags],dis⟩
  obtain ⟨x,xx,xs⟩ := not_disjoint_iff.mp dis
  refine ⟨false,by simp [flags],disjoint_left.mpr ?_⟩
  intro y yx yh
  change y ∈ shadow (color G f) V S at yh
  obtain ⟨_,z,zs,zy⟩ := mem_shadow.mp yh
  have eq := card_le_one.mp small z zs x xs
  subst z
  exact other (cl xx yx zy.ne) zy

variable [Labels α]

def move (G : SimpleGraph α) (f : Bool) (V D : Finset α) : Tree α Unit :=
  (Tree.send V f (choices D 1) (drop (color G f) V D)).bind fun W S =>
    (Tree.send W (!f) flags (fun b => if b then S else shadow (color G f) V S)).bind
      fun U _ => .done U ()

theorem move_ok (G : SimpleGraph α) (f : Bool) (dv : D ⊆ V)
    (size : V.card ≤ 2^L) (pk : 1 ≤ k)
    (sm : ∀ x ∈ D, (nbr (color G f) V x).card ≤ k) :
    Checked G V (L+2) (move G f V D) (fun U _ => U ⊆ V \ D ∨ U.card ≤ k) := by
  have short : (choices D 1).card ≤ 2^(L+1) := by
    apply (choices_size ..).trans
    have := card_le_card dv
    rw [pow_one,pow_succ]
    have pos : 0 < (2:ℕ)^L := by positivity
    omega
  have first : Checked G V (L+1) (Tree.send V f (choices D 1) (drop (color G f) V D))
      (fun W S => W = V \ drop (color G f) V D S ∧ S ⊆ D ∧ S.card ≤ 1) :=
    Checked.send (by omega) short (legal _ _ _) (fun _ m => ⟨rfl,mem_choices.mp m⟩)
  apply first.bind (n:=1)
  rintro W _ S ⟨rfl,sd,sz⟩
  let B := shadow (color G f) V S
  let W := V \ drop (color G f) V D S
  have last : Checked G W 1 (Tree.send W (!f) flags fun b => if b then S else B)
      (fun U _ => U ⊆ V \ D ∨ U.card ≤ k) := by
    apply Checked.send (by decide) (by decide) (fun _ cl => reply sz cl)
    intro b _
    by_cases empty : S = ∅
    · left
      apply sdiff_subset.trans
      simp [W,drop,empty]
    right
    have cap : B.card ≤ k := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
      have sub : B ⊆ nbr (color G f) V x := by
        intro y hy
        obtain ⟨yv,z,zs,zy⟩ := mem_shadow.mp hy
        rw [card_le_one.mp sz z zs x hx] at zy
        exact mem_nbr.mpr ⟨yv,zy⟩
      exact (card_le_card sub).trans (sm x (sd hx))
    have cover : W ⊆ S ∪ B := by
      intro x hx
      unfold W drop at hx
      rw [ite_eq_right empty] at hx
      exact by_contra fun no => (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
    cases b
    · apply (card_le_card _).trans (sz.trans pk)
      exact fun _ hx => (mem_union.mp (cover (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    · apply (card_le_card _).trans cap
      exact fun _ hx => (mem_union.mp (cover (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  exact last.thenDo (n:=0) le_rfl (fun _ _ _ ok => .done ok)

end Lemmata.PerfectComm.StabGen.Sharp.Halve
