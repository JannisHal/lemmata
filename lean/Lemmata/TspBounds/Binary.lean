module

public import Lemmata.TspBounds.Complexity
public import Lemmata.TspBounds.Intervals.Lower

/-! The interval bound for real-valued objectives. The encoding of a binary
pricing may contain a diagonal flag. It never contributes to a tour. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Binary
open Lemmata.BoundedIndependence FixedHost FixedHost.Rank FixedHost.Rank.Graphic
open Finset

variable {N : ℕ}

private def dist (P : Pricing (Fin N)) : Distance (Fin N) := fun i j => P.distance i j

private lemma sparse (P : Pricing (Fin N)) (hp : Paired.Bounded 4 P) : Sparse (dist P) := by
  refine ⟨⟨fun i j => Nat.cast_nonneg _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    simpa [dist] using (P.metric i j j).1
  · intro i j
    exact congrArg Nat.cast (P.metric i j j).2.1
  · intro i j k
    unfold dist
    exact_mod_cast (P.metric i k j).2.2
  · intro i j hij
    simp [dist,Pricing.distance,hij]
  · intro i
    refine le_trans (card_le_card ?_) (hp i)
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    by_contra hn
    by_cases hij : i = j <;> simp [dist,Pricing.distance,hij,hn] at he

private lemma agree (P : Pricing (Fin N)) (C : Circuit (Fin N)) :
    twice (dist P) C = (C.twiceCost P : ℝ) := by
  simp only [twice,dist,Circuit.twiceCost,Nat.cast_sum,Nat.cast_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [C.zero]
  · simp [Pricing.distance,h]

/-- A formulation on any larger metric family can be evaluated on just the
sparse binary prices. The chosen orders and the constraint size are unchanged. -/
private theorem enlarge {Q : Distance (Fin N) → Prop} (hq : ∀ D, Sparse D → Q D)
    (hm : ∀ D, Q D → IsMetric D) (hN : 3 ≤ N) {c : ℝ}
    (h : ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
      1 ≤ α → α ≤ 1.008994 →
        (Local.LPOn (N := N) (Paired.Bounded 4) E R α → Real.exp (c*N) ≤ Fintype.card R) ∧
        (Local.SDPOn (N := N) (Paired.Bounded 4) E R α → Real.exp (c*N) ≤ Fintype.card R)) :
    Listed.SizeBound (fun D : Subtype Q => D.val) c 1.008994 := by
  apply listed_circuits hN (fun D => (hm _ D.property).2.2.1)
  intro α ha hb E R _ _ _
  let f : {P : Pricing (Fin N) // Paired.Bounded 4 P} → Subtype Q :=
    fun P => ⟨dist P.val,hq _ (sparse P.val P.property)⟩
  obtain ⟨hl,hs⟩ := h E R α ha hb
  constructor
  · intro F
    apply hl
    refine ⟨F.H,F.data.point,F.data.price ∘ f,F.data.feasible,
      fun P C => (F.data.exact_on (f P) C).trans (agree P.val C),?_⟩
    intro P p hp
    obtain ⟨C,hC⟩ := F.data.guarantee (f P) p hp
    exact ⟨C,(agree P.val C).symm.le.trans hC⟩
  · intro F
    apply hs
    refine ⟨F.pencil,F.data.point,F.data.price ∘ f,F.data.feasible,
      fun P C => (F.data.exact_on (f P) C).trans (agree P.val C),?_⟩
    intro P p hp
    obtain ⟨C,hC⟩ := F.data.guarantee (f P) p hp
    exact ⟨C,(agree P.val C).symm.le.trans hC⟩

theorem listed : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Listed.SizeBound (fun D : {D : Fin N → Fin N → ℝ // Sparse D} => D.val) c 1.008994 := by
  obtain ⟨c,hc,N₀,h⟩ := Intervals.Binary.sparse_exponential
  refine ⟨c,hc,max 3 N₀,?_⟩
  intro N hN
  obtain ⟨h3,hn⟩ := max_le_iff.mp hN
  exact enlarge (fun _ s => s) (fun _ s => s.1) h3 (h N hn)

theorem bound : BinaryBound := by
  obtain ⟨c,hc,N₀,h⟩ := listed
  exact ⟨c,hc,N₀,fun N hn => (h N hn).requires⟩

end Lemmata.TspBounds.Binary
