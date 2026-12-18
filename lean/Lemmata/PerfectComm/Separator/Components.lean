module

public import Lemmata.PerfectComm.Separator.Card

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V : Type} {G : SimpleGraph V} {W X Y : Set V} {v x : V}

lemma AntiConn.one (G : SimpleGraph V) (x : V) : AntiConn G {x} := by
  refine ⟨⟨x,rfl⟩,?_⟩
  rintro X sub ⟨y,hy⟩ ne
  exact (ne (Set.Subset.antisymm sub
    (Set.singleton_subset_iff.mpr ((show y = x from sub hy) ▸ hy)))).elim

lemma AntiConn.add (h : AntiConn G W) (xw : x ∈ W) (nv : v ∉ W) (no : ¬G.Adj x v) :
    AntiConn G (insert v W) := by
  refine ⟨⟨v,by simp⟩,?_⟩
  intro Y sub yn ne
  by_cases e : (Y ∩ W).Nonempty
  · by_cases eq : Y ∩ W = W
    · have le : W ⊆ Y := fun z hz => (show z ∈ Y ∩ W from eq.symm ▸ hz).1
      have ny : v ∉ Y := fun hv => ne (Set.Subset.antisymm sub (Set.insert_subset hv le))
      exact ⟨x,le xw,v,by simp,ny,no⟩
    obtain ⟨a,ha,b,hb,bn,ab⟩ := h.2 _ Set.inter_subset_right e eq
    exact ⟨a,ha.1,b,Set.mem_insert_of_mem _ hb,fun by' => bn ⟨by',hb⟩,ab⟩
  · obtain ⟨y,hy⟩ := yn
    have vy : v ∈ Y := by
      rcases sub hy with rfl|yw
      · exact hy
      · exact (e ⟨y,hy,yw⟩).elim
    exact ⟨v,vy,x,Set.mem_insert_of_mem _ xw,fun xy => e ⟨x,xy,xw⟩,asymm_not no⟩

/-- A component is anticonnected and has no complement edge to the remainder. -/
structure IsPart (G : SimpleGraph V) (W X : Set V) : Prop where
  sub : X ⊆ W
  ac : AntiConn G X
  grow : ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ W → ¬G.Adj x y → y ∈ X

lemma IsPart.covers (part : IsPart G W X) (h : AntiConn G Y) (sub : Y ⊆ W)
    (hx : x ∈ X) (hy : x ∈ Y) : Y ⊆ X := by
  by_contra no
  have ne : X ∩ Y ≠ Y := fun eq => no (eq ▸ (Set.inter_subset_left : X ∩ Y ⊆ X))
  obtain ⟨u,hu,v,hv,nv,uv⟩ := h.2 _ Set.inter_subset_right ⟨x,hx,hy⟩ ne
  exact nv ⟨part.grow hu.1 (sub hv) uv,hv⟩

lemma IsPart.eq (a : IsPart G W X) (b : IsPart G W Y)
    (hx : x ∈ X) (hy : x ∈ Y) : X = Y :=
  Set.Subset.antisymm (b.covers a.ac a.sub hy hx) (a.covers b.ac b.sub hx hy)

lemma IsPart.join (a : IsPart G W X) (b : IsPart G W Y)
    (ne : X ≠ Y) {y : V} (hx : x ∈ X) (hy : y ∈ Y) : G.Adj x y :=
  by_contra fun no => ne (a.eq b (a.grow hx (b.sub hy) no) hy)

variable [Finite V]

lemma hasPart (G : SimpleGraph V) (h : x ∈ W) :
    ∃ D, IsPart G W D ∧ x ∈ D := by
  let F := {D : Set V | D ⊆ W ∧ AntiConn G D ∧ x ∈ D}
  have nf : F.Nonempty := ⟨{x},Set.singleton_subset_iff.mpr h,AntiConn.one _ _,rfl⟩
  obtain ⟨D,⟨dw,ad,xd⟩,ma⟩ := F.toFinite.exists_maximalFor id F nf
  refine ⟨D,⟨dw,ad,?_⟩,xd⟩
  intro y hy z hz no
  by_contra n
  have em : insert z D ∈ F :=
    ⟨Set.insert_subset hz dw,ad.add hy n no,Set.mem_insert_of_mem _ xd⟩
  have sub : insert z D ⊆ D := ma em (Set.subset_insert z D)
  exact n (sub (Set.mem_insert _ _))

def part (G : SimpleGraph V) (W : Set V) (x : V) : Set V :=
  if h : x ∈ W then (hasPart G h).choose else ∅

lemma part_spec (G : SimpleGraph V) (h : x ∈ W) :
    IsPart G W (part G W x) ∧ x ∈ part G W x := by
  rw [part, dite_eq_left h]
  exact (hasPart G h).choose_spec

lemma AntiConn.grow (ac : AntiConn G W) (good : Set V → Prop)
    (single : ∀ x ∈ W, good {x})
    (add : ∀ X ⊆ W, AntiConn G X → good X →
      ∀ y ∈ W, y ∉ X → ∀ x ∈ X, ¬G.Adj x y → good (insert y X)) : good W := by
  let F := {X : Set V | X ⊆ W ∧ AntiConn G X ∧ good X}
  obtain ⟨u,hu⟩ := ac.1
  have nf : F.Nonempty := ⟨{u},Set.singleton_subset_iff.mpr hu,AntiConn.one _ _,single u hu⟩
  obtain ⟨X,⟨xw,xa,xg⟩,ma⟩ := F.toFinite.exists_maximalFor id F nf
  by_cases e : X = W
  · exact e ▸ xg
  obtain ⟨x,hx,y,hy,ny,na⟩ := ac.2 X xw xa.1 e
  have em : insert y X ∈ F :=
    ⟨Set.insert_subset hy xw,xa.add hx ny na,add X xw xa xg y hy ny x hx na⟩
  have sub : insert y X ⊆ X := ma em (Set.subset_insert y X)
  exact (ny (sub (Set.mem_insert _ _))).elim

structure Prefixes (G : SimpleGraph V) (W : Set V) (F : Set (Set V)) : Prop where
  bound : F.ncard ≤ W.ncard
  ac : ∀ X ∈ F, AntiConn G X ∧ X ⊆ W
  step : ∀ P : Set V → Prop,
    (∀ x ∈ W, P {x}) →
    (∀ X ∈ F, ∀ x ∈ W, insert x X ∈ F → P X → P (insert x X)) → P W

lemma AntiConn.prefixes (ac : AntiConn G W) : ∃ F, Prefixes G W F ∧ W ∈ F := by
  refine ac.grow (fun X => ∃ F, Prefixes G X F ∧ X ∈ F) ?_ ?_
  · intro x _
    refine ⟨{{x}},⟨by simp,?_,?_⟩,rfl⟩
    · rintro _ rfl
      exact ⟨AntiConn.one _ _,Set.Subset.rfl⟩
    · intro P single _
      exact single x rfl
  · rintro X _ xa ⟨F,hF,xf⟩ y _ ny x hx no
    let F' := insert (insert y X) F
    have fi : F ⊆ F' := Set.subset_insert _ _
    have xi : X ⊆ insert y X := Set.subset_insert _ _
    refine ⟨F',⟨?_,?_,?_⟩,Set.mem_insert _ _⟩
    · rw [Set.ncard_insert_of_notMem ny]
      exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ hF.bound)
    · rintro U (rfl|hu)
      · exact ⟨xa.add hx ny no,Set.Subset.rfl⟩
      · exact ⟨(hF.ac U hu).1,(hF.ac U hu).2.trans xi⟩
    · intro P single step
      apply step X (fi xf) y (Set.mem_insert _ _) (Set.mem_insert _ _)
      exact hF.step P (fun z hz => single z (xi hz))
        (fun U hu z hz ins => step U (fi hu) z (xi hz) (fi ins))

end Lemmata.PerfectComm.Separator
