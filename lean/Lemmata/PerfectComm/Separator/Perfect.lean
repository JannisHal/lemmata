module

public import Lemmata.PerfectComm.Separator.Card

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V : Type} {G : SimpleGraph V} {n : ℕ} {f : ℕ → V}

/-- Every induced subgraph of clique number at most k is k-colorable.
    The values of the coloring outside the induced subgraph do not matter. -/
def Perfect (G : SimpleGraph V) : Prop :=
  ∀ (S : Set V) (k : ℕ), (∀ K ⊆ S, Complete G K → K.ncard ≤ k) →
    ∃ c : V → ℕ, (∀ x ∈ S, c x < k) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

def Volume (G : SimpleGraph V) : Prop :=
  ∀ (U : Set V) (k l : ℕ), (∀ K ⊆ U, Complete G K → K.ncard ≤ k) →
    (∀ S ⊆ U, Stable G S → S.ncard ≤ l) → U.ncard ≤ k*l

lemma Perfect.volume [Finite V] (h : Perfect G) : Volume G := by
  intro S k l hk hl
  obtain ⟨c,range,proper⟩ := h S k hk
  let F (i : Fin k) := {x ∈ S | c x = i.val}
  have bd (i : Fin k) (_ : i ∈ Set.univ) : (F i).ncard ≤ l := by
    refine hl _ (fun x hx => hx.1) ?_
    intro x hx y hy adj
    exact proper x hx.1 y hy.1 adj (hx.2.trans hy.2.symm)
  have sub : S ⊆ ⋃ i ∈ Set.univ, F i := by
    intro x hx
    let i : Fin k := ⟨c x,range x hx⟩
    exact Set.mem_biUnion (Set.mem_univ i) (show x ∈ F i from ⟨hx,rfl⟩)
  simpa only [Set.ncard_univ,Nat.card_fin] using
    (Set.ncard_le_ncard sub).trans (ncard_biUnion Set.univ F _ bd)

lemma Volume.dual (h : Volume G) : Volume Gᶜ := by
  intro U k l hk hl
  rw [Nat.mul_comm]
  apply h
  · intro K sub kl
    exact hl K sub fun _ hx _ hy e => e.2 (kl hx hy e.1)
  · intro S sub st
    exact hk S sub fun _ hx _ hy ne => ⟨ne,st hx hy⟩

/-- An induced cycle listed in cyclic order with indices 0 to n - 1. -/
def Cyclic (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop :=
  ∀ i j, i < j → j < n →
    f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ j = i+1 ∨ (i = 0 ∧ j+1 = n))

def OddHoleFree (G : SimpleGraph V) : Prop :=
  ∀ (n : ℕ) (f : ℕ → V), 5 ≤ n → n % 2 = 1 → Cyclic G n f → False

lemma card_below (n : ℕ) : (Set.Iio n).ncard = n := by
  rw [← Finset.coe_range,Set.ncard_coe_finset,Finset.card_range]

lemma Cyclic.different (c : Cyclic G n f) : Set.InjOn f (Set.Iio n) := by
  intro a ha b hb eq
  rcases lt_trichotomy a b with l|e|g
  · exact ((c a b l hb).1 eq).elim
  · exact e
  · exact ((c b a g ha).1 eq.symm).elim

lemma Cyclic.edge (c : Cyclic G n f) {i j : ℕ} (a : i < n) (b : j < n)
    (adj : G.Adj (f i) (f j)) :
    i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n) := by
  rcases lt_trichotomy i j with l|e|g
  · have := (c i j l b).2.mp adj
    omega
  · subst j; exact (adj.ne rfl).elim
  · have := (c j i g a).2.mp adj.symm
    omega

lemma Cyclic.clique [Finite V] (c : Cyclic G n f) (hn : 5 ≤ n)
    (K : Set V) (sub : K ⊆ f '' Set.Iio n) (cl : Complete G K) : K.ncard ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := (Set.two_lt_ncard_iff K.toFinite).mp h
  obtain ⟨i,hi,rfl⟩ := sub hx
  obtain ⟨j,hj,rfl⟩ := sub hy
  obtain ⟨k,hk,rfl⟩ := sub hz
  have a := c.edge hi hj (cl hx hy xy)
  have b := c.edge hi hk (cl hx hz xz)
  have d := c.edge hj hk (cl hy hz yz)
  change i < n at hi
  change j < n at hj
  change k < n at hk
  omega

lemma Cyclic.stable (c : Cyclic G n f) (hn : 5 ≤ n)
    (S : Set V) (sub : S ⊆ f '' Set.Iio n) (st : Stable G S) : S.ncard ≤ n/2 := by
  let X := {i : ℕ | i < n ∧ f i ∈ S}
  have xi : X ⊆ Set.Iio n := fun i h => h.1
  have xf := (Set.finite_Iio n).subset xi
  have le : S.ncard ≤ X.ncard := by
    have e : S ⊆ f '' X := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := sub hx
      exact ⟨i,⟨hi,hx⟩,rfl⟩
    exact (Set.ncard_le_ncard e (xf.image _)).trans (Set.ncard_image_le xf)
  let succ := fun i : ℕ => if i + 1 = n then 0 else i + 1
  have inj : Set.InjOn succ X := by
    rintro a ⟨ha,_⟩ b ⟨hb,_⟩ e
    unfold succ at e; split_ifs at e <;> omega
  have dis : Disjoint X (succ '' X) := by
    rw [Set.disjoint_left]
    rintro a ⟨_,ha⟩ ⟨i,⟨hi,fi⟩,rfl⟩
    apply st fi ha
    unfold succ
    split
    · exact ((c 0 i (by omega) hi).2.mpr (.inr ⟨rfl,by omega⟩)).symm
    · exact (c i (i+1) (by omega) (by omega)).2.mpr (.inl rfl)
  have isub : X ∪ (succ '' X) ⊆ Set.Iio n := by
    rintro i (hi|⟨a,⟨ha,_⟩,rfl⟩)
    · exact hi.1
    · change succ a < n
      unfold succ; split <;> omega
  have bd := Set.ncard_le_ncard isub (Set.finite_Iio _)
  rw [Set.ncard_union_eq dis xf (xf.image _), (Set.ncard_image_iff xf).mpr inj,
      card_below] at bd
  omega

lemma Volume.odd [Finite V] (h : Volume G) : OddHoleFree G := by
  intro n f hn odd c
  have bd := h _ _ _ (c.clique hn) (c.stable hn)
  rw [(Set.ncard_image_iff (Set.finite_Iio _)).mpr c.different,card_below] at bd
  omega

end Lemmata.PerfectComm.Separator
