module

public import Lemmata.TspBounds.Hamilton.Closure
public import Lemmata.TspBounds.Common.Supply

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Full shuffles in the open layers, and shuffles within each role in
the closing layers. Expose both stages using the same denominator n. -/
noncomputable section
namespace Hamilton
open Finset TspCount Filter
open FixedHost.Rank (Cube IndependentTo evaluate)
open scoped BigOperators

abbrev Level (l : ℕ) := Fin l ⊕ Fin tails
abbrev Place (l n : ℕ) := Level l × Fin n
abbrev ArrayOf (l n : ℕ) := Level l → Shuffle n
abbrev Inner (n : ℕ) := Fin 3 → Equiv.Perm (Fin n)
abbrev TailDraw (n : ℕ) := Fin tails → Inner n
abbrev Draw (l n : ℕ) := Stack l n × TailDraw n

variable {l n : ℕ}

def reassign (a : Inner n) : Shuffle n where
  toFun z := (a z.2 z.1,z.2)
  invFun z := ((a z.2).symm z.1,z.2)
  left_inv _ := Prod.ext (Equiv.symm_apply_apply _ _) rfl
  right_inv _ := Prod.ext (Equiv.apply_symm_apply _ _) rfl

def tailDraw (τ : Stack tails n) (x : TailDraw n) : Stack tails n :=
  fun i => (reassign (x i)).trans (τ i)

lemma retains {ω : Stack l n} {τ : Stack tails n} (h : Closes ω τ)
    (x : TailDraw n) : Closes ω (tailDraw τ x) := by
  exact ⟨h.wrap,h.changes⟩

def named (π : ArrayOf l n) : Port (Place l n) → Lane n :=
  fun z => π z.1.1 (z.1.2,z.2)

lemma separated (π : ArrayOf l n) : Separate (named π) :=
  fun i _ _ he => congrArg Prod.snd ((π i.1).injective he)

def front (ω : Stack l n) : Port (Site l n) → Lane n :=
  fun z => ω z.1.1 (z.1.2,z.2)

lemma exposes_front (l : ℕ) (hn : 0 < n) :
    Exposes n (front (l := l) (n := n)) := by
  let e : Port (Site l n) ↪ Fin l × Lane n :=
    ⟨fun z => (z.1.1,z.1.2,z.2), by rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩; simp; tauto⟩
  have ha : n ≤ Fintype.card (Lane n) := by simp [Lane]; omega
  exact (independent (I := Fin l) (Ω := Shuffle n) (A := Lane n) (V := Lane n) (n := n) (w := fun _ σ a => σ a)
    (fun _ => TspCount.perm hn ha (Function.Embedding.refl (Lane n)))).map e

lemma exposes_tail (τ : Stack tails n) (hn : 0 < n) :
    Exposes n (fun x => front (tailDraw τ x)) := by
  let U (i : Fin tails) (c : Fin 3) : Fin n ↪ Lane n :=
    ⟨fun a => τ i (a,c),fun _ _ h => congrArg Prod.fst ((τ i).injective h)⟩
  have h (i : Fin tails) :
      Exposes n (fun x : Inner n => fun z : Fin 3 × Fin n => U i z.1 (x z.1 z.2)) :=
    independent (I := Fin 3) (Ω := Equiv.Perm (Fin n)) (A := Fin n) (V := Lane n) (n := n) (w := fun c σ a => U i c (σ a)) (fun c =>
      TspCount.perm hn (Fintype.card_fin n).ge (U i c))
  let e : Port (Site tails n) ↪ Fin tails × Fin 3 × Fin n :=
    ⟨fun z => (z.1.1,z.2,z.1.2), by rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩; simp; tauto⟩
  exact (independent (I := Fin tails) (Ω := Inner n) (A := Fin 3 × Fin n) (V := Lane n) (n := n)
    (w := fun i x z => U i z.1 (x z.1 z.2)) h).map e

def close (ω : Stack l n) := (closes ω).choose

def board (x : Draw l n) : ArrayOf l n :=
  Sum.elim x.1 (tailDraw (close x.1) x.2)

def divide (l n : ℕ) : Port (Place l n) ↪ Port (Site l n) ⊕ Port (Site tails n) where
  toFun
    | ((.inl i,j),c) => .inl ((i,j),c)
    | ((.inr i,j),c) => .inr ((i,j),c)
  inj' := by
    rintro ⟨⟨i,j⟩,c⟩ ⟨⟨a,b⟩,d⟩
    cases i <;> cases a <;> simp

lemma exposes (l : ℕ) (hn : 0 < n) :
    Exposes n (fun x : Draw l n => named (board x)) := by
  have h := conditional (exposes_front l hn) (fun ω => exposes_tail (close ω) hn)
  have he : (fun x : Draw l n => named (board x)) =
      (fun x : Draw l n => fun p => Sum.elim (front x.1) (front (tailDraw (close x.1) x.2))
        (divide l n p)) := by
    funext x p
    rcases p with ⟨⟨i,j⟩,c⟩
    cases i <;> rfl
  rw [he]
  exact h.map (divide l n)

def full : ℕ := steps+tails

lemma places_card (n : ℕ) : Fintype.card (Place steps n) = full*n := by
  simp [Place,Level,full]

lemma lane_card (n : ℕ) : Fintype.card (Lane n) = 3*n := by simp [Lane,mul_comm]

def shifts (ω : Stack l n) := evaluate (labels (front ω))

structure Layout (n d K : ℕ) where
  ω : Stack steps n
  τ : Stack tails n
  r : Label steps n
  closed : Closes ω τ
  independent : IndependentTo (labels (named (Sum.elim ω τ))) (2*d)
  sparse : small (named (Sum.elim ω τ)) K ≤ allowance full K
  hard : sound ω r (shifts ω)

theorem layouts (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, multiplier full * d ≤ n → Nonempty (Layout n d K) := by
  filter_upwards [expected_fraction,eventually_ge_atTop (1:ℕ)] with n he hn d hd
  let p (x : Draw steps n) := fraction x.1 (shifts x.1)
  have hp : (𝔼 x, p x) < 1/4 := by
    rw [mean_pair]
    simp only [p,Fintype.expect_const]
    exact he shifts
  have hm : 0 < multiplier full := by unfold multiplier full steps tails; positivity
  obtain ⟨x,hx,hi,hs⟩ := TspCount.supply (exposes steps hn) hn (places_card n)
    (lane_card n) hd ((Nat.le_mul_of_pos_left d hm).trans hd) (fun x => separated (board x))
    p (fun x => fraction_nn _ _) hp K
  obtain ⟨r,hr⟩ := choose_label x.1 (shifts x.1) hx
  exact ⟨⟨x.1,tailDraw (close x.1) x.2,r,retains (closes x.1).choose_spec x.2,hi,hs,hr⟩⟩

end Hamilton
