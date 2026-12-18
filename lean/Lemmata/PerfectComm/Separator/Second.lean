module

public import Lemmata.PerfectComm.Separator.Reference
public import Lemmata.PerfectComm.Separator.Private

/-! The second family depends only on the chosen reference labels. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast
open Classical
variable {V A : Type} {G : SimpleGraph V} {s : Survey G A} {J : Set A}
    {L L' : A → Set V} {W : Set V} {p : Input G} {X Y : Set V} {r d : ℕ} {i : A}

lemma merge1 (h : One p r X) (k : One p d Y) : One p (r+d) (X ∩ Y) := by
  obtain ⟨D,s,b,cover⟩ := h
  obtain ⟨E,t,c,meet⟩ := k
  refine ⟨D ∪ E,Set.union_subset s t,ncard_union b c,?_⟩
  intro x hx
  by_cases inX : x ∈ X
  · obtain ⟨y,hy,e⟩ := meet ⟨hx.1,fun u => hx.2 ⟨inX,u⟩⟩
    exact ⟨y,.inr hy,e⟩
  · obtain ⟨y,hy,e⟩ := cover ⟨hx.1,inX⟩
    exact ⟨y,.inl hy,e⟩

def few (V : Type) (r : ℕ) := small (Set.univ : Set V) r

def mixes (G : SimpleGraph V) (r d : ℕ) (X : Set V) :=
  (fun (D,R) => U G D ∪ (X ∩ M G R)) '' (few V r ×ˢ few V d)

lemma mixes_le [Finite V] (G : SimpleGraph V) (r d : ℕ) (X : Set V) :
    (mixes G r d X).ncard ≤ (few V r).ncard * (few V d).ncard :=
  (Set.ncard_image_le (Set.toFinite _)).trans_eq Set.ncard_prod

lemma inU {D : Set V} (ds : D ⊆ p.S) {x : V} (hx : x ∈ p.S) : x ∉ U G D := by
  rintro ⟨y,hy,e⟩
  exact p.stable hx (ds hy) e

lemma incompatible (yes : One p r X) (no : Zero p d X)
    (avoid : ∀ C ∈ mixes G r d X, ¬Sep p C) : False := by
  obtain ⟨D,ds,b,cover⟩ := yes
  obtain ⟨R,rk,c,miss⟩ := no
  refine avoid _ ⟨(D,R),⟨⟨Set.subset_univ _,b⟩,Set.subset_univ _,c⟩,rfl⟩ ⟨?_,?_⟩
  · intro x hx
    by_cases xl : x ∈ X
    · exact .inr ⟨xl,fun y hy => or_iff_not_imp_left.mpr (p.clique hx (rk hy))⟩
    · exact .inl (cover ⟨hx,xl⟩)
  · rintro x hx (seen|⟨xl,m⟩)
    · exact inU ds hx seen
    · exact miss _ hx xl m

def finishCuts (G : SimpleGraph V) (X : Set V) :=
  (fun D => U G D ∪ X) '' few V 3

def lateBlock (G : SimpleGraph V) [Finite V] (L : A → Set V) (J : Set A) (u v x : V) :=
  part G (insert x (zone G (L '' J) u v)) x

def labels (L : A → Set V) (J : Set A) := insert Set.univ (L '' J)

lemma labels_eq (h : ∀ j ∈ J, L j = L' j) : labels L J = labels L' J := by
  unfold labels
  rw [Set.image_congr h]

lemma hits_both {Y : Set V} (hx : One p 2 X) (hy : One p 1 Y)
    (avoid : ∀ C ∈ finishCuts G (X ∩ Y), ¬Sep p C) :
    ∃ t ∈ p.S, t ∈ X ∧ t ∈ Y := by
  by_contra fail
  obtain ⟨D,ds,sz,cover⟩ := merge1 hx hy
  refine avoid _ ⟨D,⟨Set.subset_univ _,sz⟩,rfl⟩ ⟨?_,?_⟩
  · intro t ht
    exact or_iff_not_imp_right.mpr fun no => cover ⟨ht,no⟩
  · rintro t ht (d|a)
    · exact inU ds ht d
    · exact fail ⟨t,ht,a⟩

variable [Finite V]

def blocks (G : SimpleGraph V) (L : A → Set V) (J : Set A) : Set (Set V) :=
  Set.range (fun x => ({x} : Set V)) ∪
  Set.range (fun t : V × V × V => lateBlock G L J t.1 t.2.1 t.2.2)

lemma block_ac (h : W ∈ blocks G L J) : AntiConn G W := by
  rcases h with ⟨x,rfl⟩|⟨⟨u,v,x⟩,rfl⟩
  · exact AntiConn.one _ _
  · exact (part_spec G (Set.mem_insert x (zone G (L '' J) u v))).1.ac

lemma blocks_le (G : SimpleGraph V) (L : A → Set V) (J : Set A) :
    (blocks G L J).ncard ≤ Nat.card V + Nat.card V^3 := by
  refine (ncard_union (ncard_range _) (ncard_range _)).trans_eq ?_
  rw [Nat.card_prod,Nat.card_prod]; ring

def chain (G : SimpleGraph V) (W : Set V) : Set (Set V) :=
  if h : AntiConn G W then h.prefixes.choose else ∅

lemma chain_spec (h : AntiConn G W) : Prefixes G W (chain G W) :=
  by rw [chain,dite_eq_left h]; exact h.prefixes.choose_spec.1

def late (G : SimpleGraph V) (L : A → Set V) (J : Set A) :=
  ⋃ W ∈ blocks G L J, (⋃ P ∈ chain G W, mixes G 3 1 (Common G P)) ∪
     (⋃ Y ∈ labels L J, finishCuts G (Common G W ∩ Y))

lemma late_eq (h : ∀ j ∈ J, L j = L' j) : late G L J = late G L' J := by
  have eq : blocks G L J = blocks G L' J := by
    unfold blocks lateBlock
    rw [Set.image_congr h]
  unfold late
  rw [eq,labels_eq h]

lemma late_le [Finite A] (G : SimpleGraph V) (L : A → Set V) (J : Set A) :
    (late G L J).ncard ≤ (Nat.card V + Nat.card V^3) *
      (Nat.card V*((few V 3).ncard*(Nat.card V+1)) + (J.ncard+1)*(few V 3).ncard) := by
  have l : (labels L J).ncard ≤ J.ncard+1 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (Set.ncard_image_le J.toFinite))
  have small1 : (few V 1).ncard ≤ Nat.card V + 1 := by
    simpa [few] using (small_bound (Set.univ : Set V) 1)
  apply le_trans _ (Nat.mul_le_mul_right _ (blocks_le G L J))
  apply ncard_biUnion
  intro W w
  refine ncard_union ?_ ?_
  · have c := (chain_spec (block_ac w)).bound.trans (Set.ncard_le_card _)
    apply le_trans _ (Nat.mul_le_mul_right _ c)
    exact ncard_biUnion _ _ _ (fun P _ => (mixes_le G 3 1 _).trans
      (Nat.mul_le_mul_left _ small1))
  · apply le_trans _ (Nat.mul_le_mul_right _ l)
    exact ncard_biUnion _ _ _ (fun Y _ => Set.ncard_image_le (Set.toFinite _))

lemma parity_sharp (h : Parity G) (hw : AntiConn G W) (p : Input G) :
    One p 2 (Common G W) ∨ Zero p 1 (Common G W) := by
  let Q := p.S ∩ Common G W
  let P := p.K \ Common G W
  by_cases hq : Q.Nonempty
  · by_cases hv : ∀ i ∈ P, ∃ x ∈ Q, G.Adj i x
    · have l : Lam Q P G.Adj := h hw Set.inter_subset_right
        (p.stable.mono Set.inter_subset_left) (fun _ hx => hx.2)
        (p.clique.mono Set.sdiff_subset)
      obtain ⟨x,hx,y,hy,cover⟩ := l.two hq hv
      left
      refine ⟨{x,y},Set.insert_subset hx.1 (Set.singleton_subset_iff.mpr hy.1),
        by simpa using Set.ncard_insert_le x ({y} : Set V),?_⟩
      intro i hi
      rcases cover i hi with e|e
      · exact ⟨x,by simp,e⟩
      · exact ⟨y,by simp,e⟩
    · push Not at hv
      obtain ⟨i,hi,miss⟩ := hv
      right
      refine ⟨{i},Set.singleton_subset_iff.mpr hi.1,by simp,?_⟩
      intro x hx hxw hxm
      rcases hxm i rfl with he|e
      · exact hi.2 (he ▸ hxw)
      · exact miss x ⟨hx,hxw⟩ e.symm
  · exact .inr ⟨∅,Set.empty_subset _,by simp,fun x hx hxl => (hq ⟨x,hx,hxl⟩).elim⟩

lemma read_prefix (par : Parity G)
    (avoid : ∀ C ∈ late G s.L J, ¬Sep (s.q i) C)
    (w : W ∈ blocks G s.L J) (sub : W ⊆ s.L i) :
    One (s.q i) 2 (Common G W) := by
  have pre := chain_spec (block_ac w)
  refine pre.step (fun P => One (s.q i) 2 (Common G P)) ?_ ?_
  · intro x hx
    rw [show Common G {x} = O G x from by ext; simp [Common,O]]
    exact (s.yes i x (sub hx)).2.mono (by decide)
  · intro X _ x xw add yes
    refine (parity_sharp par (pre.ac _ add).1 _).resolve_right ?_
    intro no
    have eq : Common G (insert x X) = Common G X ∩ O G x := by
      ext t
      simp only [Common,O,Set.mem_ofPred,Set.mem_inter_iff,Set.forall_mem_insert,and_comm]
    have y : One (s.q i) 3 (Common G (insert x X)) := by
      rw [eq]
      exact merge1 yes (s.yes i x (sub xw)).2
    refine incompatible y no ?_
    intro C hc
    exact avoid C (Set.mem_iUnion₂.mpr ⟨W,w,.inl (Set.mem_iUnion₂.mpr ⟨_,add,hc⟩)⟩)

end Lemmata.PerfectComm.Separator.Fast
