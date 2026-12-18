module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Local verification. Tests, laminar set systems and graph notation. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} {G : SimpleGraph V}

abbrev O (G : SimpleGraph V) (x : V) : Set V := {y | G.Adj x y}
abbrev Cl (G : SimpleGraph V) (x : V) : Set V := {y | x = y ∨ G.Adj x y}
abbrev Common (G : SimpleGraph V) (W : Set V) : Set V := {x | ∀ w ∈ W, G.Adj w x}

lemma asymm_not {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm

def Complete (G : SimpleGraph V) (P : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ P → ∀ ⦃y⦄, y ∈ P → x ≠ y → G.Adj x y

def Stable (G : SimpleGraph V) (Q : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → ¬G.Adj x y

lemma Complete.mono {P Q : Set V} (h : Complete G P) (hs : Q ⊆ P) : Complete G Q :=
  fun _ hx _ hy => h (hs hx) (hs hy)

lemma Stable.mono {P Q : Set V} (h : Stable G P) (hs : Q ⊆ P) : Stable G Q :=
  fun _ hx _ hy => h (hs hx) (hs hy)

structure Input (G : SimpleGraph V) where
  K : Set V
  S : Set V
  clique : Complete G K
  stable : Stable G S
  disj : ∀ ⦃x⦄, x ∈ K → x ∈ S → False

def Input.dual (p : Input G) : Input Gᶜ where
  K := p.S
  S := p.K
  clique := fun _ hx _ hy ne => ⟨ne, p.stable hx hy⟩
  stable := fun _ hx _ hy h => h.2 (p.clique hx hy h.1)
  disj := fun _ hx hy => p.disj hy hx

def Sep (p : Input G) (C : Set V) : Prop :=
  p.K ⊆ C ∧ ∀ x ∈ p.S, x ∉ C

lemma Sep.of_dual {p : Input G} {C : Set V} (h : Sep p.dual C) : Sep p Cᶜ :=
  ⟨fun _ hx => h.2 _ hx, fun _ hx hn => hn (h.1 hx)⟩

/-- An induced four-vertex path cannot have its two middle vertices outside
    the test while its two endpoints are inside. -/
def Clean (G : SimpleGraph V) (L : Set V) : Prop :=
  ∀ ⦃p p' x y : V⦄, p ∉ L → p' ∉ L → x ∈ L → y ∈ L →
    G.Adj p p' → ¬G.Adj x y →
    G.Adj p x → ¬G.Adj p' x → ¬G.Adj p y → G.Adj p' y → False

def NoFive (G : SimpleGraph V) : Prop := ∀ v, Clean G (O G v)

lemma Clean.dual {L : Set V} (h : Clean G L) : Clean Gᶜ Lᶜ := by
  intro p q x y hp hq hx hy pq xy px qx py qy
  have ep : p ∈ L := not_not.mp hp
  have eq : q ∈ L := not_not.mp hq
  have xq : G.Adj x q := by
    have ne : q ≠ x := fun e => hx (e ▸ eq)
    exact (by_contra fun no => qx ⟨ne, asymm_not no⟩)
  have yp : G.Adj y p := by
    have ne : p ≠ y := fun e => hy (e ▸ ep)
    exact (by_contra fun no => py ⟨ne, asymm_not no⟩)
  have ne : x ≠ y := by rintro rfl; exact px.2 yp.symm
  have e : G.Adj x y := by_contra fun no => xy ⟨ne,no⟩
  exact h hx hy eq ep e (asymm_not pq.2) xq (asymm_not qy.2) (asymm_not px.2) yp

lemma NoFive.closed (h : NoFive G) (v : V) : Clean G (Cl G v) := by
  intro p q x y hp hq hx hy pq xy px qx py qy
  have vx : G.Adj v x := hx.resolve_left (by rintro rfl; exact hp (.inr px.symm))
  have vy : G.Adj v y := hy.resolve_left (by rintro rfl; exact hq (.inr qy.symm))
  exact h v (fun a => hp (.inr a)) (fun a => hq (.inr a)) vx vy pq xy px qx py qy

lemma NoFive.dual (h : NoFive G) : NoFive Gᶜ := by
  intro v
  have he : O Gᶜ v = (Cl G v)ᶜ := by
    ext x; simp [O, Cl, SimpleGraph.compl_adj]
  rw [he]
  exact (h.closed v).dual

def AntiConn (G : SimpleGraph V) (W : Set V) : Prop :=
  W.Nonempty ∧ ∀ X : Set V, X ⊆ W → X.Nonempty → X ≠ W →
    ∃ x ∈ X, ∃ y ∈ W, y ∉ X ∧ ¬G.Adj x y

/-- Laminarity of the sets of missed points, expressed by a forbidden
    three-point pattern. -/
def Lam (Q : Set V) (P : Set A) (sees : A → V → Prop) : Prop :=
  ∀ ⦃i⦄, i ∈ P → ∀ ⦃j⦄, j ∈ P →
    ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → ∀ ⦃z⦄, z ∈ Q →
    sees i x → ¬sees j x → ¬sees i y → sees j y → ¬sees i z → ¬sees j z → False

def Parity (G : SimpleGraph V) : Prop :=
  ∀ ⦃W Q P : Set V⦄, AntiConn G W → Q ⊆ Common G W → Stable G Q →
    P ⊆ (Common G W)ᶜ → Complete G P → Lam Q P G.Adj

lemma Lam.two [Finite A] {Q : Set V} {P : Set A} {sees : A → V → Prop}
    (l : Lam Q P sees) (hne : Q.Nonempty)
    (h : ∀ i ∈ P, ∃ x ∈ Q, sees i x) :
    ∃ x ∈ Q, ∃ y ∈ Q, ∀ i ∈ P, sees i x ∨ sees i y := by
  obtain ⟨x,hx⟩ := hne
  by_cases all : ∀ i ∈ P, sees i x
  · exact ⟨x,hx,x,hx,fun i hi => .inl (all i hi)⟩
  push Not at all
  let D := {i ∈ P | ¬sees i x}
  have dn : D.Nonempty := by
    obtain ⟨i,hi,miss⟩ := all
    exact ⟨i,hi,miss⟩
  let f (i : A) := {y ∈ Q | ¬sees i y}
  obtain ⟨j,⟨hj,jx⟩,max⟩ := D.toFinite.exists_maximalFor f D dn
  obtain ⟨y,hy,jy⟩ := h j hj
  refine ⟨x,hx,y,hy,?_⟩
  intro i hi
  by_contra! hiy
  have le : f j ⊆ f i := by
    intro z hz
    refine ⟨hz.1,fun iz => ?_⟩
    exact l hi hj hz.1 hy hx iz hz.2 hiy.2 jy hiy.1 jx
  have back : f i ⊆ f j := max ⟨hi,hiy.1⟩ le
  exact (back (show y ∈ f i from ⟨hy,hiy.2⟩)).2 jy
end Lemmata.PerfectComm.Separator
