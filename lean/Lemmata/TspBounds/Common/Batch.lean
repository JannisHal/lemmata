module

public import Lemmata.TspBounds.Common.EdgeColors
public import Lemmata.TspBounds.Common.Swap

@[expose] public section

namespace Lemmata.TspBounds

/-! Process a matching of edges, skipping pairs already on one cycle.
Each old successor either stays put or moves to a matching neighbour. -/
noncomputable section
namespace TspCount.Merge
open Finset Road
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Road V E}
variable {p q r : Equiv.Perm V} {D : V → V → ℝ} {B : ℝ} {S : Finset E}

def potential (D : V → V → ℝ) (B : ℝ) (p : Equiv.Perm V) :=
  value p D + 2 * B * number p

structure Progress (D : V → V → ℝ) (B : ℝ) (p q : Equiv.Perm V) : Prop where
  cuts : ∀ f, Fixed q f → Fixed p f
  cost : potential D B q ≤ potential D B p

lemma Progress.refl (p : Equiv.Perm V) : Progress D B p p := ⟨fun _ h => h,le_rfl⟩
lemma Progress.trans (h : Progress D B p q) (g : Progress D B q r) : Progress D B p r :=
  ⟨fun f hf => h.cuts f (g.cuts f hf),g.cost.trans h.cost⟩

def Seen (G : Road V E) (S : Finset E) (p : Equiv.Perm V) :=
  ∀ f, Fixed p f → ∀ e ∈ S, f (G.src e) ↔ f (G.dst e)

def Moves (G : Road V E) (S : Finset E) (p q : Equiv.Perm V) :=
  ∀ x, q x = p x ∨ ∃ e ∈ S, ∃ y, G.Touches e x y ∧ q x = p y

lemma one (hd : Metric D) (hb : 0 ≤ B) (p : Equiv.Perm V) (a b : V) (hab : D a b ≤ B) :
    ∃ q, Progress D B p q ∧ (∀ f, Fixed q f → (f a ↔ f b)) ∧ (q = p ∨ q = swap p a b) := by
  by_cases he : cell p a = cell p b
  · exact ⟨p,.refl p,cell_eq.mp he,.inl rfl⟩
  refine ⟨swap p a b,⟨fun _ hf => (inherit_fixed he hf).1,?_⟩,
    fun _ hf => (inherit_fixed he hf).2,.inr rfl⟩
  have hn : (number (swap p a b):ℝ) + 1 ≤ number p := by
    exact_mod_cast (show number (swap p a b) + 1 ≤ number p from drop he)
  unfold potential
  linarith [swap_value hd p a b,mul_le_mul_of_nonneg_left hn hb]

omit [Fintype V] [DecidableEq V] in
lemma Moves.fixed (m : Moves G S p q) (x) (hx : ∀ e ∈ S, ¬ G.endpoint e x) :
    q x = p x := by
  rcases m x with h|⟨e,he,y,hy,_⟩
  · exact h
  · exact (hx e he (hy.elim (fun h => .inl h.1) (fun h => .inr h.2))).elim

omit [Fintype V] in
lemma Moves.add [DecidableEq E] {e : E} (h : G.Matching (insert e S)) (he : e ∉ S) (m : Moves G S p q)
    (hu : r = q ∨ r = swap q (G.src e) (G.dst e)) : Moves G (insert e S) p r := by
  have stay (x) (hx : G.endpoint e x) : q x = p x :=
    m.fixed x (fun a ha hv => he ((h e (mem_insert_self _ _) a (mem_insert_of_mem ha) x hx hv).symm ▸ ha))
  intro x
  have keep (heq : r x = q x) : r x = p x ∨ ∃ a ∈ insert e S, ∃ y, G.Touches a x y ∧ r x = p y := by
    rw [heq]
    rcases m x with hh|⟨a,ha,hy⟩
    · exact .inl hh
    · exact .inr ⟨a,mem_insert_of_mem ha,hy⟩
  rcases hu with hu|hu
  · exact keep (congrArg (fun z : Equiv.Perm V => z x) hu)
  by_cases ha : x = G.src e
  · subst x
    exact .inr ⟨e,mem_insert_self _ _,_,.inl ⟨rfl,rfl⟩,
      by rw [hu]; simpa [swap] using stay _ (.inr rfl)⟩
  by_cases hb : x = G.dst e
  · subst x
    exact .inr ⟨e,mem_insert_self _ _,_,.inr ⟨rfl,rfl⟩,
      by rw [hu]; simpa [swap] using stay _ (.inl rfl)⟩
  exact keep (by simp [hu,swap,Equiv.swap_apply_of_ne_of_ne ha hb])

theorem batch (hd : Metric D) (hb : 0 ≤ B) (hg : ∀ e, D (G.src e) (G.dst e) ≤ B)
    (p : Equiv.Perm V) (h : G.Matching S) :
    ∃ q, Progress D B p q ∧ Seen G S q ∧ Moves G S p q := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p,.refl p,by simp [Seen],fun _ => .inl rfl⟩
  | @insert e S he ih =>
    obtain ⟨q,hq,hs,hm⟩ := ih (fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    obtain ⟨r,hr,hf,hu⟩ := one hd hb q _ _ (hg e)
    refine ⟨r,hq.trans hr,?_,hm.add h he hu⟩
    intro f hfix a ha
    rcases mem_insert.mp ha with rfl|ha'
    · exact hf f hfix
    · exact hs f (hr.cuts f hfix) a ha'

end TspCount.Merge
