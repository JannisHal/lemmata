module

public import Lemmata.TspBounds.Hamilton.Physical

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Missing host edges have distance exactly three. The intervening
contact is city 4. A shortcut of length two would use either an edge
between the opposite contacts or two attachments of the same tie. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)

namespace Bundle
variable {C E H : Type} {s : H → Strip} {G : Road C E} {L : Road C H}

lemma inner_same {a b : H} {x : (s a).Node} {y : (s b).Node}
    (h : (bundle s G L).graph.Adj (mid a x) (mid b y)) : a = b := by
  obtain ⟨_,e,he⟩ := h
  rcases e with e|((j|j)|⟨j,e⟩)
  · rcases he with ⟨h,_⟩|⟨h,_⟩ <;> exact (Sum.inl_ne_inr h).elim
  · rcases he with ⟨h,_⟩|⟨h,_⟩ <;> exact (Sum.inl_ne_inr h).elim
  · rcases he with ⟨h,_⟩|⟨h,_⟩ <;> exact (Sum.inl_ne_inr h).elim
  · rcases he with ⟨h,k⟩|⟨h,k⟩
    · exact (mid_inj s h).symm.trans (mid_inj s k)
    · exact (mid_inj s k).symm.trans (mid_inj s h)

lemma attachment {a : H} {x : C} {y : (s a).Node}
    (h : (bundle s G L).graph.Adj (.inl x) (mid a y)) :
    (x = L.src a ∧ y = 0) ∨ (x = L.dst a ∧ y = (s a).last) := by
  obtain ⟨_,e,he⟩ := h
  rcases e with e|((j|j)|e)
  · rcases he with ⟨_,h⟩|⟨h,_⟩ <;> exact (Sum.inl_ne_inr h).elim
  · rcases he with ⟨h,k⟩|⟨h,_⟩
    · have hja : j = a := mid_inj s k
      subst j
      exact .inl ⟨(Sum.inl.inj h).symm,by simpa [bundle,join,first,mid,entry,eq_comm] using k⟩
    · exact (Sum.inl_ne_inr h).elim
  · rcases he with ⟨h,k⟩|⟨h,_⟩
    · have hja : j = a := mid_inj s k
      subst j
      exact .inr ⟨(Sum.inl.inj h).symm,by simpa [bundle,join,finalEdge,mid,eq_comm] using k⟩
    · exact (Sum.inl_ne_inr h).elim
  · rcases he with ⟨h,_⟩|⟨_,h⟩ <;> exact (Sum.inr_ne_inl h).elim

lemma plain {x y : C} (h : (bundle s G L).graph.Adj (.inl x) (.inl y)) :
    G.graph.Adj x y := by
  obtain ⟨hn,e,he⟩ := h
  refine ⟨fun h => hn (congrArg _ h),?_⟩
  rcases e with e|((j|j)|e)
  · exact ⟨e,by simpa [Touches,bundle,join,change] using he⟩
  all_goals rcases he with ⟨_,h⟩|⟨_,h⟩ <;> exact (Sum.inr_ne_inl h).elim

end Bundle

lemma distance_three {W : Type} {G : SimpleGraph W} {x y a b : W}
    (h₁ : G.Adj x a) (h₂ : G.Adj a b) (h₃ : G.Adj b y)
    (hne : x ≠ y) (hn : ¬ G.Adj x y) (hc : ∀ v, G.Adj x v → G.Adj y v → False) :
    G.dist x y = 3 := by
  have hh : G.dist x y ≤ 3 := SimpleGraph.dist_le (.cons h₁ (.cons h₂ (.cons h₃ .nil)))
  have ht : 2 < G.edist x y := SimpleGraph.two_lt_edist_iff.mpr ⟨hne,hn,Set.eq_empty_iff_forall_notMem.mpr
    (fun v hv => hc v hv.1 hv.2)⟩
  have hr := h₁.reachable.trans (h₂.reachable.trans h₃.reachable)
  rw [← hr.coe_dist_eq_edist] at ht
  have hl : 2 < G.dist x y := by exact_mod_cast ht
  omega

variable {I V : Type} (P : Network I V) (b c : Cube I) (σ : Equiv.Perm I) (s : Tie I → Strip)

namespace Network

lemma nonadj (i : I) :
    ¬ (P.frame b).graph.Adj (i,3) (i,5) := by
  rintro ⟨_,(⟨j,a⟩|p),h⟩
  · have hh : ∀ a, ¬ ((Row.start a = 3 ∧ Row.start a + 1 = 5) ∨
        (Row.start a = 5 ∧ Row.start a + 1 = 3)) := by decide +kernel
    exact hh a (h.elim (fun h => .inl ⟨congrArg Prod.snd h.1,congrArg Prod.snd h.2⟩)
      (fun h => .inr ⟨congrArg Prod.snd h.1,congrArg Prod.snd h.2⟩))
  · rcases h with ⟨h,k⟩|⟨h,k⟩ <;>
      exact P.different_back p ((congrArg Prod.fst h).trans (congrArg Prod.fst k).symm)

lemma via_four (i : I) (k : Fin 12) (hk : k = 3 ∨ k = 5) :
    (P.road b σ s).graph.Adj (.inl (i,k)) (.inl (i,4)) := by
  rcases hk with rfl|rfl
  · exact ⟨by simp,.inl (.inl (i,2)),.inl ⟨rfl,rfl⟩⟩
  · exact ⟨by simp,.inl (.inl (i,3)),.inr ⟨rfl,rfl⟩⟩

lemma detour (i : I) (a : Fin 6) (ha : loose a) (hbc : b i ≠ c i) :
    (P.graph b σ s).dist ((P.physical c σ s).src (Bundle.entry (i,a)))
      ((P.physical c σ s).dst (Bundle.entry (i,a))) = 3 := by
  let k := exchange true (left a)
  have he : exchange (c i) (left a) = exchange (b i) k := by
    exact (by decide +kernel : ∀ x y j, x ≠ y → exchange y j = exchange x (exchange true j))
      _ _ _ hbc
  rw [P.entry_formula c σ s i a ha,he]
  have hl := (loose_left a).mp ha
  have hk : k = 3 ∨ k = 5 := by unfold k; rcases hl with h|h <;> rw [h] <;> decide
  have hleft : (ties σ).src (i,a) = (i,left a) := by rcases ha with rfl|rfl <;> rfl
  have hne : (i,k) ≠ (ties σ).src (i,a) ∧ (i,k) ≠ (ties σ).dst (i,a) := by
    rcases ha with rfl|rfl <;> simp [ties,shift,k,left,right,exchange]
  have hno : ¬ (P.frame b).graph.Adj (i,k) (i,left a) := by
    unfold k
    rcases hl with h|h
    · rw [h]; exact fun he => P.nonadj b i he.symm
    · rw [h]; exact P.nonadj b i
  let p := rename b s
  let G := P.road b σ s
  let Y : City s := Bundle.mid (i,a) 0
  have adj (x y) : (P.graph b σ s).Adj (p x) (p y) ↔ G.graph.Adj x y := G.adj_change p x y
  have h₃ : G.graph.Adj (.inl (i,left a)) Y :=
    ⟨Sum.inl_ne_inr,Bundle.entry (i,a),.inl ⟨congrArg Sum.inl hleft,rfl⟩⟩
  change (P.graph b σ s).dist (p (.inl (i,k))) (p Y) = 3
  apply distance_three ((adj _ _).mpr (P.via_four b σ s i _ hk))
    ((adj _ _).mpr (P.via_four b σ s i _ hl).symm) ((adj _ _).mpr h₃)
  · exact p.injective.ne Sum.inl_ne_inr
  · rw [adj]
    exact fun h => (Bundle.attachment h).elim (fun h => hne.1 h.1) (fun h => hne.2 h.1)
  · intro v
    obtain ⟨v,rfl⟩ := p.surjective v
    rw [adj,adj]
    intro hx hy
    rcases v with x|⟨j,x⟩
    · rcases Bundle.attachment hy.symm with ⟨rfl,_⟩|⟨_,he⟩
      · rw [hleft] at hx
        exact hno (Bundle.plain hx)
      · exact (s (i,a)).ne_last he
    · have hj : (i,a) = j := Bundle.inner_same hy
      subst j
      exact (Bundle.attachment hx).elim (fun h => hne.1 h.1) (fun h => hne.2 h.1)

end Network
end Hamilton
