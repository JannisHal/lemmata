module

public import Lemmata.TspBounds.Hamilton.Bundle

@[expose] public section

namespace Lemmata.TspBounds

/-! Project the odd part to the graph with unsplit ties. Every omitted
tie is worth two, whether or not its interior contains a cycle. Closed
regions in the projected graph can be lifted disjointly. -/
noncomputable section
namespace Hamilton.Bundle
open Finset TspCount TspCount.Road
variable {C E H J : Type} {s : H → Strip}

def shadow (p : Edge s E → ℕ) : E ⊕ H → ℕ := Sum.elim (old p) (p ∘ entry)

def interior (s : H → Strip) (a : H) : Town s C → Prop :=
  Sum.elim (fun _ => False) (fun u => u.1 = a)

def omitted (p : Edge s E → ℕ) (a : H) (v : Town s C) :=
  p (entry a) = 0 ∧ interior s a v

def lift (L : Road C H) (p : Edge s E → ℕ) (f : C → Prop) : Town s C → Prop :=
  Sum.elim f (fun u => 0 < p (entry u.1) ∧ f (L.src u.1))

variable {G : Road C E} {L : Road C H} {p : Edge s E → ℕ}

lemma stable_omitted (ha : ∀ a, p (entry a) = p (exit a)) (a : H) :
    (bundle s G L).Stable p (omitted p a) := by
  rw [stable_iff]
  refine ⟨fun _ _ => Iff.rfl,?_,?_,fun _ _ _ => Iff.rfl⟩
  · intro b hb
    simp [omitted,interior,mid]
    grind
  · intro b hb
    rw [← ha] at hb
    simp [omitted,interior,mid]
    grind

lemma stable_lift (ha : ∀ a, p (entry a) = p (exit a)) {f : C → Prop}
    (hf : (G.join L).Stable (shadow p) f) :
    (bundle s G L).Stable p (lift L p f) := by
  rw [stable_iff]
  refine ⟨fun e => hf (.inl e),?_,?_,fun _ _ _ => Iff.rfl⟩
  · intro b hb
    exact ⟨fun h => ⟨hb,h⟩,And.right⟩
  · intro b hb
    rw [← ha] at hb
    have ht : f (L.src b) ↔ f (L.dst b) := hf (.inr b) hb
    exact ⟨fun h => ⟨hb,ht.mpr h⟩,fun h => ht.mp h.2⟩

variable [DecidableEq C] [DecidableEq H] [Fintype H] [Fintype E] [Fintype C]

omit [DecidableEq C] [Fintype C] in
lemma cross_interior (s : H → Strip) (G : Road C E) (L : Road C H) (p : Edge s E → ℕ) (a : H) :
    (bundle s G L).cross p (interior s a) = p (entry a) + p (exit a) := by
  classical
  have he (h : H) (x : C) (y : (s h).Node) :
      jump (interior s a) (.inl x) (mid h y) = if h = a then 1 else 0 := by
    by_cases hz : h = a <;> simp [jump,interior,mid,hz]
  rw [bundle,cross_join,cross_join,cross_join]
  have h₁ : (G.change Sum.inl).cross (p ∘ Sum.inl) (interior s a) = 0 :=
    cross_zero _ (fun _ _ => Iff.rfl)
  have h₂ : (innerRoad s C).cross ((p ∘ Sum.inr) ∘ Sum.inr) (interior s a) = 0 :=
    cross_zero _ (fun _ _ => Iff.rfl)
  rw [h₁,h₂,zero_add,add_zero]
  simp [cross,first,finalEdge,he,entry,exit]

lemma parity (he : ∀ v, Even ((bundle s G L).deg p v)) (hp : ∀ e, p e ≤ 1) (a : H) :
    p (entry a) = p (exit a) := by
  have ht := cross_even he (interior s a)
  rw [cross_interior,Nat.even_iff] at ht
  have := hp (entry a)
  have := hp (exit a)
  omega

omit [Fintype C] in
lemma core_shadow (G : Road C E) (L : Road C H) (ha : ∀ a, p (entry a) = p (exit a)) (x : C) :
    (bundle s G L).deg p (.inl x) = (G.join L).deg (shadow p) x := by
  rw [core_deg,deg_join]
  simp [deg,inc,shadow,ha,mul_add,sum_add_distrib]

omit [Fintype C] in
lemma interior_cost (G : Road C E) (L : Road C H) (p : Edge s E → ℕ) (a : H) :
    (if p (entry a) = 0 then 2 else 0) ≤
      (∑ x : (s a).Node, (bundle s G L).hole p (mid a x)) +
      (bundle s G L).credit p (omitted p a) := by
  split
  next hz =>
    by_cases h : (bundle s G L).paid p (omitted p a)
    · rw [credit_eq h]; omega
    have hv (x : (s a).Node) : (bundle s G L).deg p (mid a x) = 0 :=
      Nat.eq_zero_of_not_pos fun hx => h ⟨mid a x,⟨hz,rfl⟩,hx⟩
    simp [hole,hv,Strip.Node]; omega
  next => omega

variable [Fintype J] [Nonempty C] {m : Edge s E → ℕ}

theorem compress (hm : (bundle s G L).Spanning m)
    (h3 : ∀ x, (G.join L).deg (fun _ => 1) x ≤ 3) (B : J → C → Prop)
    (hs : ∀ j, (G.join L).Stable (shadow (oddPart m)) (B j))
    (hd : ∀ j k x, B j x → B k x → j = k) :
    Fintype.card (Town s C) + (∑ x, (G.join L).hole (shadow (oddPart m)) x) +
      (∑ a, if oddPart m (entry a) = 0 then 2 else 0) +
      (∑ j, (G.join L).credit (shadow (oddPart m)) (B j)) ≤ (∑ e, m e) + 2 := by
  classical
  let p := oddPart m
  have ha : ∀ a, p (entry a) = p (exit a) := parity hm.odd_even (oddPart_le m)
  let A : H ⊕ J → Town s C → Prop := Sum.elim (omitted p) (lift L p ∘ B)
  have ha3 (v : Town s C) : (bundle s G L).deg (fun _ => 1) v ≤ 3 := by
    rcases v with x|⟨a,x⟩
    · rw [core_all]; simpa only [deg_join,Function.comp_def] using h3 x
    · change (bundle s G L).deg _ (mid a x) ≤ 3
      rw [inner_all]
      split <;> omega
  have hast (j) : (bundle s G L).Stable p (A j) := by
    cases j with
    | inl a => exact stable_omitted ha a
    | inr j => exact stable_lift ha (hs j)
  have hdis : ∀ j k x, A j x → A k x → j = k := by
    rintro (a|j) (b|k) (x|⟨c,x⟩) <;>
      simp only [A,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,omitted,interior,lift,
        Sum.inl.injEq,Sum.inr.injEq] <;> grind
  have h := hm.charge ha3 A hast hdis
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type] at h
  have ht := sum_le_sum (s := univ) (fun a _ => interior_cost G L p a)
  rw [sum_add_distrib] at ht
  have hb : (∑ j, (G.join L).credit (shadow p) (B j)) ≤
      ∑ j, (bundle s G L).credit p (A (.inr j)) := by
    refine sum_le_sum fun j _ => ?_
    unfold credit
    split
    next hj =>
      obtain ⟨x,hx,hg⟩ := hj
      rw [ite_eq_left (show (bundle s G L).paid p (A (.inr j)) from
        ⟨.inl x,hx,by rw [core_shadow G L ha]; exact hg⟩)]
    next => omega
  have he : ∑ x, (bundle s G L).hole p (.inl x) = ∑ x, (G.join L).hole (shadow p) x := by
    simp only [hole,core_shadow G L ha]
  change Fintype.card (Town s C) + (∑ x, (G.join L).hole (shadow p) x) +
    (∑ a, if p (entry a) = 0 then 2 else 0) +
    (∑ j, (G.join L).credit (shadow p) (B j)) ≤ _
  dsimp only [p,A,Sum.elim_inl,mid] at ht h hb he ⊢
  refine le_trans ?_ h
  dsimp only [Town] at *
  omega

end Hamilton.Bundle
