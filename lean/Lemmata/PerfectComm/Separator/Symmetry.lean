module

public import Lemmata.PerfectComm.Separator.Survey

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} {G : SimpleGraph V} (s : Survey G A)

lemma Survey.forward {i j : A} (ne : i ≠ j) (sub : s.L i ⊆ s.L j) :
    ¬s.e i j ∧ s.e j i := by
  constructor
  · intro h
    obtain ⟨x,hx,a,_⟩ := s.ok j (s.edge _ _ ne.symm h) (s.top _) (s.bot _) (s.bot _) _ (.inr rfl)
    exact s.sout _ x hx (sub a)
  · by_contra no
    obtain ⟨x,hx,_,_,a,_⟩ := s.ok i (s.top _) (s.top _) (s.nonedge _ _ ne no) (s.bot _) _ (.inl rfl)
    exact a (sub (s.kin i hx))

variable [Finite V]

lemma Clean.noCross {L P Q : Set V} (h : Clean G L)
    (cp : Complete G P) (sq : Stable G Q) (pl : P ⊆ Lᶜ) (ql : Q ⊆ L)
    (np : P.Nonempty)
    (miss : ∀ p ∈ P, ∃ q ∈ Q, ¬G.Adj p q)
    (cover : ∀ q ∈ Q, ∃ p ∈ P, G.Adj p q) : False := by
  let row : V → Set V := fun p => {q ∈ Q | G.Adj p q}
  obtain ⟨p,hp,ma⟩ := P.toFinite.exists_maximalFor row P np
  obtain ⟨q,hq,pq⟩ := miss p hp
  obtain ⟨t,ht,tq⟩ := cover q hq
  have ne : p ≠ t := by rintro rfl; contradiction
  have sub : row p ⊆ row t := by
    intro x hx
    refine ⟨hx.1,by_contra fun nt => ?_⟩
    exact h (pl hp) (pl ht) (ql hx.1) (ql hq) (cp hp ht ne) (sq hx.1 hq) hx.2 nt pq tq
  have le : row t ⊆ row p := ma ht sub
  exact pq (le (show q ∈ row t from ⟨hq,tq⟩)).2

lemma Survey.cross {i j : A} {X Y Z W L : Set V} (cl : Clean G L)
    (x : Pos (s.q i) (s.T i) X) (y : Pos (s.q i) (s.T i) Y)
    (z : Neg (s.q j) (s.T j) Z) (w : Neg (s.q j) (s.T j) W)
    (a : X ⊆ s.L j) (b : Y ⊆ L) (c : s.L i ⊆ Z) (d : L ⊆ W) : False := by
  let P := {p ∈ (s.q j).K | p ∉ Z ∧ p ∉ W}
  let Q := {q ∈ (s.q i).S | q ∈ X ∧ q ∈ Y}
  obtain ⟨p,hp,_,_,h⟩ := s.ok j (s.top _) (s.top _) z w _ (.inl rfl)
  refine cl.noCross (P:=P) (Q:=Q) ((s.q j).clique.mono (fun _ hx => hx.1))
    ((s.q i).stable.mono (fun _ hx => hx.1)) (fun _ hp h => hp.2.2 (d h))
    (fun _ hq => b hq.2.2) ⟨p,hp,h⟩ ?_ ?_
  · intro v hv
    obtain ⟨u,hu,ux,uy,vn,_⟩ := s.ok i x y (s.no _ _ (fun h => hv.2.1 (c h))) (s.bot _) _ (.inr rfl)
    exact ⟨u,⟨hu,ux,uy⟩,fun e => vn (.inr e)⟩
  · intro v hv
    obtain ⟨u,hu,vu,_,ok⟩ := s.ok j (s.yes _ _ (a hv.2.1)) (s.top _) z w _ (.inl rfl)
    exact ⟨u,⟨hu,ok⟩,G.adj_symm vu⟩

lemma Survey.backward (hf : NoFive G) {i j : A} (ne : i ≠ j) (a : ¬s.e i j) (b : s.e j i) :
    s.L i ⊆ s.L j := by
  intro v vi
  by_contra vj
  exact s.cross (hf v) (s.edge _ _ ne b) (s.yes _ v vi) (s.nonedge _ _ ne.symm a)
    (s.no _ v vj) Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl (fun _ h => .inr h)

lemma Survey.noChain (hf : NoFive G) {i j k : A} (ij : i ≠ j) (jk : j ≠ k)
    (a : s.L i ⊆ s.L j) (b : s.L j ⊆ s.L k) : False := by
  have ik : i ≠ k := by rintro rfl; exact (s.forward ij a).1 (s.forward jk b).2
  have ki := s.forward ik (a.trans b)
  exact s.cross (s.clean hf j) (s.edge _ _ ik ki.2) (s.edge _ _ ij (s.forward ij a).2)
    (s.nonedge _ _ ik.symm ki.1) (s.nonedge _ _ jk.symm (s.forward jk b).1)
    Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl

lemma Survey.symmetricSet [Finite A] (hf : NoFive G) :
    ∃ B : Set A, Nat.card A ≤ 2*B.ncard ∧
      ∀ i ∈ B, ∀ j ∈ B, s.e i j ↔ s.e j i := by
  let D := {j | ∃ i, i ≠ j ∧ s.L i ⊆ s.L j}
  have b : ∃ B : Set A, Nat.card A ≤ 2*B.ncard ∧
      ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬s.L i ⊆ s.L j := by
    by_cases h : Nat.card A ≤ 2*D.ncard
    · refine ⟨D,h,?_⟩
      rintro i ⟨u,ne,le⟩ j _ ij sub
      exact s.noChain hf ne ij le sub
    · refine ⟨Dᶜ,?_,fun i _ j hj ne le => hj ⟨i,ne,le⟩⟩
      have un := Set.ncard_union_le D Dᶜ
      rw [Set.union_compl_self,Set.ncard_univ] at un
      omega
  obtain ⟨B,hb,anti⟩ := b
  refine ⟨B,hb,?_⟩
  intro i hi j hj
  by_cases e : i = j
  · subst j; rfl
  exact ⟨fun yes => by_contra fun no => anti j hj i hi (Ne.symm e) (s.backward hf (Ne.symm e) no yes),
     fun yes => by_contra fun no => anti i hi j hj e (s.backward hf e no yes)⟩

end Lemmata.PerfectComm.Separator
