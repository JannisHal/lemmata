module

public import Lemmata.PerfectComm.Separator.Early

/-! Passing positions, complementation and the symmetric antichain. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} {G : SimpleGraph V} {p : Input G} {T : Set (Set V)}

structure Survey (G : SimpleGraph V) (A : Type) where
  q : A → Input G
  L : A → Set V
  e : A → A → Prop
  T : A → Set (Set V)
  ok : ∀ i, Realizes (q i) (T i)
  top : ∀ i, Pos (q i) (T i) Set.univ
  bot : ∀ i, Neg (q i) (T i) ∅
  yes : ∀ i x, x ∈ L i → Pos (q i) (T i) (O G x)
  no : ∀ i x, x ∉ L i → Neg (q i) (T i) (Cl G x)
  edge : ∀ i j, i ≠ j → e j i → Pos (q i) (T i) (L j)
  nonedge : ∀ i j, i ≠ j → ¬e j i → Neg (q i) (T i) (L j)

lemma Survey.kin (s : Survey G A) (i : A) : (s.q i).K ⊆ s.L i := by
  intro x hx
  by_contra no
  obtain ⟨y,hy,_,_,n,_⟩ := s.ok i (s.top i) (s.top i) (s.no _ _ no) (s.bot i) _ (.inl rfl)
  exact n (or_iff_not_imp_left.mpr ((s.q i).clique hx hy))

lemma Survey.sout (s : Survey G A) (i : A) (x) (hx : x ∈ (s.q i).S) : x ∉ s.L i := by
  intro yes
  obtain ⟨y,hy,a,_⟩ := s.ok i (s.yes _ _ yes) (s.top i) (s.bot i) (s.bot i) _ (.inr rfl)
  exact (s.q i).stable hx hy a

lemma Survey.clean (s : Survey G A) (hf : NoFive G) (i : A) : Clean G (s.L i) := by
  intro a b x y na nb hx hy ab xy ax bx ay by'
  obtain ⟨z,_,xz,yz,az,bz⟩ := s.ok i (s.yes _ _ hx) (s.yes _ _ hy)
    (s.no _ _ na) (s.no _ _ nb) _ (.inl rfl)
  exact hf z (fun h => az (.inr h.symm)) (fun h => bz (.inr h.symm))
    (G.adj_symm xz) (G.adj_symm yz) ab xy ax bx ay by'

lemma clean_of_ok [Finite V] (hf : NoFive G) (L : Set (Set V)) (ok : Realizes p (tests G L)) :
    Clean G (label p) := by
  intro a b x y na nb hx hy ab xy ax bx ay by'
  obtain ⟨z,_,xz,yz,az,bz⟩ := ok
    (X:=O G x) (Y:=O G y) (Z:=O G a) (W:=O G b)
    ⟨.inl (.inr (.inl ⟨_,rfl⟩)),hx⟩ ⟨.inl (.inr (.inl ⟨_,rfl⟩)),hy⟩
    ⟨.inl (.inr (.inl ⟨_,rfl⟩)),((hf a).test p).resolve_left na⟩
    ⟨.inl (.inr (.inl ⟨_,rfl⟩)),((hf b).test p).resolve_left nb⟩ _ (.inl rfl)
  exact hf z (asymm_not az) (asymm_not bz) (G.adj_symm xz) (G.adj_symm yz) ab xy ax bx ay by'

lemma survey_of_ok [Finite V] (hf : NoFive G) (q : A → Input G) (L : A → Set (Set V))
    (ok : ∀ i, Realizes (q i) (tests G (L i))) (incl : ∀ i j, i ≠ j → label (q j) ∈ L i) :
    ∃ s : Survey G A, s.q = q ∧ s.L = fun i => label (q i) := by
  refine ⟨⟨q,fun i => label (q i),fun j i => One (q i) 1 (label (q j)),
    fun i => tests G (L i),ok,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i; exact ⟨.inl (.inl (by simp)),∅,by simp,by simp,by simp⟩
  · intro i; exact ⟨.inl (.inl (by simp)),∅,by simp,by simp,by simp⟩
  · intro i x a; exact ⟨.inl (.inr (.inl ⟨_,rfl⟩)),a⟩
  · intro i x h
    refine ⟨.inl (.inr (.inr ⟨_,rfl⟩)),?_⟩
    by_cases xk : x ∈ (q i).K
    · obtain ⟨R,rk,rs,r⟩ := ((hf x).test (q i)).resolve_left h
      exact ⟨R,rk,rs,fun y hy a => r y hy (a.resolve_left (by rintro rfl; exact (q i).disj xk hy))⟩
    · apply ((hf.closed x).test (q i)).resolve_left
      rintro ⟨D,dS,ds,d⟩
      exact h ⟨D,dS,ds,fun y hy => d ⟨hy.1,fun a => hy.2 (a.resolve_left (fun eq => xk (eq.symm ▸ hy.1)))⟩⟩
  · exact fun i j ne e => ⟨.inr (incl _ _ ne),e⟩
  · exact fun i j ne h => ⟨.inr (incl _ _ ne),((clean_of_ok hf _ (ok j)).test _).resolve_left h⟩

lemma Pos.flip {X : Set V} (h : Pos p T X) : Neg p.dual ((·ᶜ) '' T) Xᶜ :=
  ⟨Set.mem_image_of_mem _ h.1,h.2.dual⟩
lemma Neg.flip {X : Set V} (h : Neg p T X) : Pos p.dual ((·ᶜ) '' T) Xᶜ :=
  ⟨Set.mem_image_of_mem _ h.1,h.2.dual⟩

lemma Realizes.dual (ok : Realizes p T) : Realizes p.dual ((·ᶜ) '' T) := by
  have po (X) (h : Neg p.dual ((·ᶜ) '' T) X) : Pos p T Xᶜ := by
    obtain ⟨⟨Y,yt,rfl⟩,R,rk,rs,r⟩ := h
    rw [compl_compl]
    refine ⟨yt,R,rk,rs,fun x hx => ?_⟩
    by_contra no
    refine r x hx.1 hx.2 (fun y hy => or_iff_not_imp_left.mpr fun ne => ⟨ne,?_⟩)
    exact fun e => no ⟨y,hy,e⟩
  have ne (X) (h : Pos p.dual ((·ᶜ) '' T) X) : Neg p T Xᶜ := by
    obtain ⟨⟨Y,yt,rfl⟩,R,rk,rs,r⟩ := h
    rw [compl_compl]
    refine ⟨yt,R,rk,rs,fun x hx xy hm => ?_⟩
    obtain ⟨y,hy,h⟩ := r ⟨hx,fun no => no xy⟩
    exact h.2 ((hm y hy).resolve_left h.1)
  intro X Y Z W x y z w B hb
  obtain ⟨a,ab,hz,hw,hx,hy⟩ := ok (po _ z) (po _ w) (ne _ x) (ne _ y) B hb.symm
  exact ⟨a,ab,not_not.mp hx,not_not.mp hy,hz,hw⟩

def Survey.dual (s : Survey G A) : Survey Gᶜ A where
  q i := (s.q i).dual
  L i := (s.L i)ᶜ
  e i j := ¬s.e i j
  T i := (·ᶜ) '' s.T i
  ok i := (s.ok i).dual
  top i := by simpa using (s.bot i).flip
  bot i := by simpa using (s.top i).flip
  yes i x h := by
    rw [show O Gᶜ x = (Cl G x)ᶜ from by ext; simp [O,Cl,SimpleGraph.compl_adj]]
    exact (s.no i x h).flip
  no i x h := by
    rw [show Cl Gᶜ x = (O G x)ᶜ from by
      ext y; by_cases eq : x = y <;> simp [Cl,O,SimpleGraph.compl_adj,eq]]
    exact (s.yes i x (not_not.mp h)).flip
  edge i j ne e := (s.nonedge i j ne e).flip
  nonedge i j ne e := (s.edge i j ne (not_not.mp e)).flip

def Hom (s : Survey G A) (H : Set A) : Prop :=
  ∀ i ∈ H, ∀ j ∈ H, i ≠ j → s.e i j

end Lemmata.PerfectComm.Separator
