module

public import Lemmata.BoundedIndependence.Stable.Blocks
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A bounded-degree common conflict graph, including unused names and padding.
Valid names encode local views. Invalid names never receive positive weight. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
namespace Stable
abbrev Sol {V : Type} (G : SimpleGraph V) := {s : Finset V // IsIndependentSet G s}

def Bounded {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ v, (univ.filter fun w => G.Adj v w).card ≤ D

variable {B V : Type} {N C D L : ℕ}
structure Names (U : B → Finset V) (C N : ℕ) where
  name : B → (V → Bool) → Fin N
  same : ∀ i j x y, name i x = name j y ↔ i = j ∧ ∀ v ∈ U i, x v = y v
  pool : B → Finset (Fin N)
  size : ∀ i, (pool i).card ≤ C
  mem : ∀ i x, name i x ∈ pool i

lemma names [Fintype B] (U : B → Finset V) (h : ∀ i, (U i).card ≤ D)
    (hn : Fintype.card B * 2^D ≤ N) : Nonempty (Names U (2^D) N) := by
  have ha (j : B) : Nonempty (((U j) → Bool) ↪ Fin (2^D)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (h j)
  let a := fun j => Classical.choice (ha j)
  obtain ⟨b⟩ : Nonempty ((B × Fin (2^D)) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod,Fintype.card_fin] using hn)
  refine ⟨⟨fun j x => b (j,a j (fun v => x v)),?_,
    fun j => univ.image fun r => b (j,r),fun _ => card_image_le.trans (by simp),
    fun j x => mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩⟩
  intro i j x y
  rw [b.injective.eq_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,he⟩
    exact ⟨rfl,fun v hv => congrFun ((a i).injective he) ⟨v,hv⟩⟩
  · rintro ⟨rfl,he⟩
    exact ⟨rfl,congrArg (a i) (funext fun v => he v v.property)⟩

namespace Names
variable {U : B → Finset V} (H : Names U C N)

def graph : SimpleGraph (Fin N) where
  Adj p q := ∃ i j x y v, H.name i x = p ∧ H.name j y = q ∧ v ∈ U i ∧ v ∈ U j ∧ x v ≠ y v
  symm := by
    constructor
    rintro p q ⟨i,j,x,y,v,hp,hq,hi,hj,he⟩
    exact ⟨j,i,y,x,v,hq,hp,hj,hi,Ne.symm he⟩
  loopless := by
    constructor
    rintro p ⟨i,j,x,y,v,hp,hq,hi,_,he⟩
    exact he (((H.same _ _ _ _).mp (hp.trans hq.symm)).2 v hi)

variable [Fintype B]
theorem bounded [DecidableEq V] (hD : ∀ i, (U i).card ≤ D)
    (hL : ∀ v, (univ.filter fun j => v ∈ U j).card ≤ L) : Bounded H.graph (D*L*C) := by
  intro p
  by_cases hp : ∃ i x, H.name i x = p
  · obtain ⟨i,x,rfl⟩ := hp
    let T (v : V) := univ.filter fun j => v ∈ U j
    have sub : (univ.filter fun q => H.graph.Adj (H.name i x) q) ⊆
        ((U i).biUnion T).biUnion H.pool := by
      intro q hq
      obtain ⟨a,j,w,y,v,ha,rfl,hv,hj,_⟩ := (mem_filter.mp hq).2
      have he := ((H.same _ _ _ _).mp ha).1
      subst a
      exact mem_biUnion.mpr ⟨j,mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hj⟩⟩,H.mem j y⟩
    exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ C (fun j _ => H.size j)).trans
      (Nat.mul_le_mul_right _ ((card_biUnion_le_card_mul _ _ L (fun v _ => hL v)).trans
        (Nat.mul_le_mul_right _ (hD i)))))
  · have he : (univ.filter fun q => H.graph.Adj p q) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨i,_,x,_,_,hi,_⟩ := (mem_filter.mp hq).2
      exact hp ⟨i,x,hi⟩
    rw [he,card_empty]; exact Nat.zero_le _

def code (x : V → Bool) : Sol H.graph := by
  refine ⟨univ.image (fun i => H.name i x),?_⟩
  intro p hp q hq h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  obtain ⟨a,b,y,z,v,ha,hb,hv,hw,he⟩ := h
  exact he ((((H.same _ _ _ _).mp ha).2 v hv).trans (((H.same _ _ _ _).mp hb).2 v hw).symm)

omit [Fintype B] in
theorem complete (s : Sol H.graph) : ∃ x : V → Bool, ∀ i y, H.name i y ∈ s.val → H.name i x = H.name i y := by
  let P (v : V) := ∃ i y, H.name i y ∈ s.val ∧ v ∈ U i ∧ y v = true
  refine ⟨fun v => decide (P v),fun i y hy => (H.same _ _ _ _).mpr ⟨rfl,fun v hv => ?_⟩⟩
  by_cases h : P v
  · rw [decide_eq_true h]
    obtain ⟨j,z,hz,hj,hz'⟩ := h
    by_contra hn
    exact s.property _ hz _ hy ⟨j,i,z,y,v,rfl,rfl,hj,hv,hz'.symm ▸ hn⟩
  · rw [decide_eq_false h]
    cases he : y v
    · rfl
    · exact (h ⟨i,y,hy,hv,he⟩).elim

variable {I : Type} [DecidableEq I] [Fintype I] {k : ℕ} (e : B × Fin k ≃ I)
  (S : I → Finset V)

def price (z : Cube I) : Finset (Fin N) := univ.filter fun p =>
  ∃ i y, H.name i y = p ∧ i ∈ agree e z (evaluate S y)

theorem exact_value (hU : ∀ j, ∀ i ∈ tests e j, S i ⊆ U j) (x : Cube V) (z : Cube I) :
    ((H.code x).val ∩ H.price e S z).card = (agree e z (evaluate S x)).card := by
  have he : (H.code x).val ∩ H.price e S z =
      (agree e z (evaluate S x)).image (fun j => H.name j x) := by
    ext p
    constructor
    · intro hp
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp h₁
      obtain ⟨i,y,hy,hi⟩ := (mem_filter.mp h₂).2
      obtain ⟨rfl,hs⟩ := (H.same _ _ _ _).mp hy
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun r hr => ?_⟩,rfl⟩
      rw [(mem_filter.mp hi).2 r hr,evaluate,evaluate,parity,parity]
      rw [sum_congr rfl (fun v hv => congrArg Bool.toNat (hs v (hU i r hr hv)))]
    · intro hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact mem_inter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,
        mem_filter.mpr ⟨mem_univ _,j,x,rfl,hj⟩⟩
  rw [he,card_image_of_injective _ (fun i j h => ((H.same _ _ _ _).mp h).1)]

theorem dominates (s : Sol H.graph) (z : Cube I) : ∃ x,
    (s.val ∩ H.price e S z).card ≤ ((H.code x).val ∩ H.price e S z).card := by
  obtain ⟨x,hx⟩ := H.complete s
  refine ⟨x,card_le_card fun p hp => ?_⟩
  obtain ⟨hs,hp⟩ := mem_inter.mp hp
  obtain ⟨i,y,rfl,_⟩ := (mem_filter.mp hp).2
  exact mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,hx i y hs⟩,hp⟩
end Names
end Stable
