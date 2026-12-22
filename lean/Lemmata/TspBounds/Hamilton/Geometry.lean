module

public import Lemmata.TspBounds.Hamilton.Detour

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The host is the union on fixed labels. Outside any input graph the
remaining host edges form a matching and are at distance three. -/
noncomputable section
namespace Hamilton.Network
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)
variable {I V : Type} {P : Network I V} {b : Cube I} {σ : Equiv.Perm I}
variable {s : Tie I → Strip} {x y : City s}

lemma missing (hh : (P.host σ s).Adj x y) (ha : ¬ (P.graph b σ s).Adj x y) :
    ∃ c i a, loose a ∧ b i ≠ c i ∧ (P.physical c σ s).Touches (Bundle.entry (i,a)) x y := by
  obtain ⟨c,hc⟩ := hh
  obtain ⟨e,he⟩ := hc.2
  have hm : movedAt b c s e := by
    by_contra hn
    have hu := P.unchanged b c σ s e hn
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ha hu
    · exact ha hu.symm
  obtain ⟨i,a,hl,hb,rfl⟩ := hm
  exact ⟨c,i,a,hl,hb,he⟩

lemma stretch (hh : (P.host σ s).Adj x y) (ha : ¬ (P.graph b σ s).Adj x y) :
    (P.graph b σ s).dist x y = 3 := by
  obtain ⟨c,i,a,hl,hb,he⟩ := missing hh ha
  have hd := P.detour b c σ s i a hl hb
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hd
  · rw [SimpleGraph.dist_comm]; exact hd

def additional (s : Tie I → Strip) : Road (City s) (Tie I) :=
  ⟨fun h => .inl (h.1,exchange true (left h.2)),fun h => Bundle.mid h 0⟩

lemma extra (hh : (P.host σ s).Adj x y) (ha : ¬ (P.graph (fun _ => false) σ s).Adj x y) :
    ∃ h, (additional s).Touches h x y := by
  obtain ⟨c,i,a,hl,hb,he⟩ := missing hh ha
  have ht : c i = true := by simpa using hb
  refine ⟨(i,a),?_⟩
  unfold Touches at he
  rw [P.entry_formula c σ s i a hl,ht] at he
  exact he

lemma additional_matching {z : City s} (hy : ∃ h, (additional s).Touches h x y)
    (hz : ∃ h, (additional s).Touches h x z) : y = z := by
  have hs : Function.Injective (additional s).src := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hh : ∀ a b, exchange true (left a) = exchange true (left b) → a = b := by decide +kernel
    change Sum.inl (β := Bundle.Inner s) (i,exchange true (left a)) = Sum.inl (j,exchange true (left b)) at h
    simp only [Sum.inl.injEq,Prod.mk.injEq] at h; exact Prod.ext h.1 (hh a b h.2)
  have hd : Function.Injective (additional s).dst := fun _ _ h => Bundle.mid_inj s h
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hb with ⟨h,k⟩|⟨h,k⟩
  · rw [hs h] at k; exact k
  · exact (Sum.inr_ne_inl k).elim
  · exact (Sum.inl_ne_inr h).elim
  · rw [hd k] at h; exact h

variable [Fintype I] [DecidableEq I]

lemma host_degree (P : Network I V) (σ : Equiv.Perm I) (s : Tie I → Strip) (x : City s) :
    valency (P.host σ s) x ≤ 4 := by
  classical
  let G := P.graph (fun _ => false) σ s
  let H := P.host σ s
  let S := univ.filter (G.Adj x)
  let T := univ.filter (H.Adj x)
  have he {y} (h : y ∈ T \ S) : ∃ a, (additional s).Touches a x y :=
    extra (P := P) (σ := σ) (mem_filter.mp (mem_sdiff.mp h).1).2
      (fun hy => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hy⟩))
  have hs : S ⊆ T := fun _ hy => mem_filter.mpr ⟨mem_univ _,P.sub _ _ _ (mem_filter.mp hy).2⟩
  have ht : (T \ S).card ≤ 1 := card_le_one.mpr fun _ hy _ hz => additional_matching (he hy) (he hz)
  have hg : S.card ≤ 3 := (P.degrees_physical (fun _ => false) σ s x).1
  rw [card_sdiff_of_subset hs] at ht
  change T.card ≤ 4
  omega

end Hamilton.Network
