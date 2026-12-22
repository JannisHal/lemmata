module

public import Lemmata.TspBounds.Common.Batch
public import Lemmata.TspBounds.Common.Factor

@[expose] public section

namespace Lemmata.TspBounds

/-! A bounded-degree road allows a single tour by a bounded number
of matching rounds. The cost estimate uses the selected metric, while
the maximum-leg estimate is simultaneous over all comparison metrics. -/
noncomputable section
namespace TspCount.Merge
open Finset Road
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Road V E}
variable {p q : Equiv.Perm V} {D : V → V → ℝ} {B : ℝ} {d : ℕ}

def Short (G : Road V E) (p : Equiv.Perm V) (r : ℕ) :=
  ∀ (M : V → V → ℝ) (A : ℝ), Metric M → 0 ≤ A → (∀ e, M (G.src e) (G.dst e) ≤ A) →
    ∀ x, M x (p x) ≤ A*r

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma through {M : V → V → ℝ} {A : ℝ} (hm : Metric M)
    (hg : ∀ e, M (G.src e) (G.dst e) ≤ A) {x y e} (he : G.Touches e x y) : M x y ≤ A := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hg e
  · rw [hm.symm]; exact hg e

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma Short.step {S : Finset E} (h : Short G p d) (m : Moves G S p q) :
    Short G q (d+1) := by
  intro M A hm ha hg x
  have hh := h M A hm ha hg
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  rcases m x with hx|⟨e,_,y,he,hx⟩
  · rw [hx]; exact (hh x).trans (le_add_of_nonneg_right ha)
  · rw [hx,add_comm]
    exact (hm.triangle x y _).trans (add_le_add (through hm hg he) (hh y))

lemma rounds {I : Type} [DecidableEq I] (c : E → I)
    (hc : ∀ j, G.Matching (univ.filter fun e => c e = j))
    (hd : Metric D) (hb : 0 ≤ B) (hg : ∀ e, D (G.src e) (G.dst e) ≤ B)
    (hp : Short G p 1) (S : Finset I) :
    ∃ q, Progress D B p q ∧ (∀ f, Fixed q f → ∀ e, c e ∈ S → (f (G.src e) ↔ f (G.dst e))) ∧
      Short G q (S.card+1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,.refl _,by simp,by simpa using hp⟩
  | @insert j S hj ih =>
    obtain ⟨q,hq,hs,hm⟩ := ih
    obtain ⟨r,hr,hf,hu⟩ := batch hd hb hg q (hc j)
    refine ⟨r,hq.trans hr,?_,by rw [card_insert_of_notMem hj]; exact hm.step hu⟩
    intro f hfix e he
    rcases mem_insert.mp he with hje|he'
    · exact hf f hfix e (mem_filter.mpr ⟨mem_univ _,hje⟩)
    · exact hs f (hr.cuts f hfix) e he'

theorem merge (hd : Metric D) (hb : 0 ≤ B) (hg : ∀ e, D (G.src e) (G.dst e) ≤ B)
    (hl : G.Linked (fun _ => 1)) (hdeg : ∀ v, G.deg (fun _ => 1) v ≤ d) (hp : Short G p 1) :
    ∃ C : Tour V, C.cost D ≤ potential D B p ∧ Short G C.visit (2*d+2) := by
  obtain ⟨c,hc⟩ := colors hdeg
  obtain ⟨q,hq,hs,hm⟩ := rounds c hc hd hb hg hp univ
  have hq' : Single q := fun f h => hl f (fun e _ =>
    hs f (fun v => (h v).symm) e (mem_univ _))
  rw [card_univ,Fintype.card_fin] at hm
  exact ⟨⟨q,hq'⟩,(le_add_of_nonneg_right
    (show 0 ≤ 2*B*number q by positivity)).trans hq.cost,hm⟩

variable {m : E → ℕ}

omit [DecidableEq V] [Fintype E] [Fintype V] in
lemma orientation_short (p : G.Orientation m) : Short G p.visit 1 := by
  intro M A hm _ hg x
  obtain ⟨_,_,he⟩ := p.follows x
  simpa using through hm hg he

omit [DecidableEq V] [Fintype E] in
lemma orientation_cells (p : G.Orientation m) : cell p.visit = G.part m := by
  funext x
  ext y
  simp only [cell,Road.part,mem_filter,mem_univ,true_and]
  constructor
  · intro h f hf
    apply h f
    intro v _
    obtain ⟨e,he,ht⟩ := p.follows v
    change f v ↔ f (p.visit v)
    have hh := hf e he
    rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at hh
    · exact hh
    · exact hh.symm
  · exact fun h f hf => h f (p.stable f fun v => (hf v Nat.zero_lt_one).symm)

omit [DecidableEq V] in
lemma orientation_value (p : G.Orientation m) {w : E → ℕ} (hd : Metric D)
    (hg : ∀ e, D (G.src e) (G.dst e) ≤ w e) :
    value p.visit D ≤ prices m w := by
  let f (z : Copy m) := (w z.1:ℝ)
  calc
    _ ≤ ∑ v, f (p.send v) := sum_le_sum fun v _ => by
      have ht := p.edge v
      change D v (p.visit v) ≤ w (p.send v).1
      have hh := hg (p.send v).1
      rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at hh
      · exact hh
      · rw [hd.symm]; exact hh
    _ = ∑ z, f z := p.send.sum_comp f
    _ = _ := by simp [f,prices,Fintype.sum_sigma]

end TspCount.Merge
