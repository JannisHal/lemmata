module

public import Lemmata.PerfectComm.Separator.Basic

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V : Type} {G : SimpleGraph V}

def U (G : SimpleGraph V) (D : Set V) : Set V := {x | ∃ y ∈ D, G.Adj x y}
def M (G : SimpleGraph V) (R : Set V) : Set V := {x | ∀ y ∈ R, x = y ∨ G.Adj x y}

def One (p : Input G) (r : ℕ) (L : Set V) : Prop :=
  ∃ D ⊆ p.S, D.ncard ≤ r ∧ p.K \ L ⊆ U G D

def Zero (p : Input G) (r : ℕ) (L : Set V) : Prop :=
  ∃ R ⊆ p.K, R.ncard ≤ r ∧ ∀ x ∈ p.S, x ∈ L → x ∉ M G R

def Test (G : SimpleGraph V) (r : ℕ) (L : Set V) : Prop :=
  ∀ p : Input G, One p r L ∨ Zero p r L

lemma Zero.dual {p : Input G} {r : ℕ} {L : Set V} (h : Zero p r L) :
    One p.dual r Lᶜ := by
  obtain ⟨R,hR,sz,h⟩ := h
  refine ⟨R,hR,sz,?_⟩
  intro x hx
  have hn := h x hx.1 (not_not.mp hx.2)
  change ¬∀ y ∈ R, x = y ∨ G.Adj x y at hn
  push Not at hn
  obtain ⟨y,hy,ne,na⟩ := hn
  exact ⟨y,hy,ne,na⟩

lemma One.dual {p : Input G} {r : ℕ} {L : Set V} (h : One p r L) :
    Zero p.dual r Lᶜ := by
  obtain ⟨D,hD,sz,h⟩ := h
  refine ⟨D,hD,sz,?_⟩
  intro x hx hn hm
  obtain ⟨y,hy,e⟩ := h ⟨hx,hn⟩
  rcases hm y hy with eq | ha
  · exact e.ne eq
  · exact ha.2 e

lemma One.mono {p : Input G} {r t : ℕ} {L : Set V} (h : One p r L) (le : r ≤ t) :
    One p t L := by
  obtain ⟨D,hD,sz,h⟩ := h
  exact ⟨D,hD,sz.trans le,h⟩

lemma Zero.mono {p : Input G} {r t : ℕ} {L : Set V} (h : Zero p r L) (le : r ≤ t) :
    Zero p t L := by
  obtain ⟨D,hD,sz,h⟩ := h
  exact ⟨D,hD,sz.trans le,h⟩

lemma Test.mono {r t : ℕ} {L : Set V} (h : Test G r L) (le : r ≤ t) :
    Test G t L := fun p => (h p).imp (·.mono le) (·.mono le)

variable [Finite V]

lemma Clean.test {L : Set V} (hc : Clean G L) : Test G 1 L := by
  intro p
  let P := p.K \ L
  by_cases hn : P.Nonempty
  · let row (x : V) := {y ∈ p.S ∩ L | G.Adj x y}
    obtain ⟨x, ⟨hx,hxl⟩, mini⟩ := P.toFinite.exists_minimalFor row P hn
    by_cases rn : (row x).Nonempty
    · obtain ⟨y, ⟨hy,hyl⟩,xy⟩ := rn
      left
      refine ⟨{y},Set.singleton_subset_iff.mpr hy,by simp,?_⟩
      intro z hz
      refine ⟨y,rfl,?_⟩
      by_contra zy
      have ne : x ≠ z := by rintro rfl; contradiction
      have le : row z ⊆ row x := by
        intro w hw
        refine ⟨hw.1,by_contra fun xw => ?_⟩
        exact hc hxl hz.2 hyl hw.1.2 (p.clique hx hz.1 ne) (p.stable hy hw.1.1)
          xy zy xw hw.2
      have back : row x ⊆ row z := mini hz le
      exact zy (back (show y ∈ row x from ⟨⟨hy,hyl⟩,xy⟩)).2
    · right
      refine ⟨{x},Set.singleton_subset_iff.mpr hx,by simp,?_⟩
      intro y hy hyl hm
      rcases hm x rfl with he|e
      · exact hxl (he ▸ hyl)
      · exact rn ⟨y,⟨hy,hyl⟩,e.symm⟩
  · exact .inl ⟨∅,Set.empty_subset _,by simp,fun x hx => (hn ⟨x,hx⟩).elim⟩

lemma Parity.test {W : Set V} (h : Parity G) (hw : AntiConn G W) :
    Test G 2 (Common G W) := by
  intro p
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
end Lemmata.PerfectComm.Separator
