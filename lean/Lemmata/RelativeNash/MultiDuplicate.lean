module

public import Lemmata.RelativeNash.MultiUpper
public import Lemmata.RelativeNash.Factors

@[expose] public section

/-!
# Duplicating actions in games with finitely many players

Given surjections `π i : β i → α i`, the game `A ∘ π` has the same approximate
equilibria after pushing strategies forward along `π`, and pushing forward does not
increase supports. This lets lower bounds be stated with exactly `n` actions.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.Multi
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- The game with duplicated actions. -/
def pull (π : ∀ i, β i → α i) (A : ι → Pure α → ℝ) : ι → Pure β → ℝ :=
  fun i σ => A i (fun j => π j (σ j))

/-- Push a mixed profile forward. -/
def push (π : ∀ i, β i → α i) (x : Mixed β) : Mixed α :=
  fun i a => ∑ b ∈ univ.filter (fun b => π i b = a), x i b

lemma push_dist (π : ∀ i, β i → α i) {x : Mixed β} (hx : Dist x) : Dist (push π x) := by
  intro i
  refine ⟨fun a => sum_nonneg fun b _ => (hx i).1 b, ?_⟩
  unfold push
  rw [Finset.sum_fiberwise univ (π i) (x i)]
  exact (hx i).2

lemma prob_push (π : ∀ i, β i → α i) (x : Mixed β) (σ : Pure α) :
    prob (push π x) σ = ∑ τ : Pure β, if (fun j => π j (τ j)) = σ then prob x τ else 0 := by
  unfold prob push
  simp only [sum_filter]
  rw [Fintype.prod_sum (fun j b => if π j b = σ j then x j b else 0)]
  refine sum_congr rfl fun τ _ => ?_
  by_cases h : (fun j => π j (τ j)) = σ
  · rw [ite_eq_left h]
    refine prod_congr rfl fun j _ => ?_
    rw [ite_eq_left (congrFun h j)]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, π j (τ j) ≠ σ j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

lemma ext_pull (π : ∀ i, β i → α i) (G : Pure α → ℝ) (x : Mixed β) :
    Multi.ext (fun τ => G (fun j => π j (τ j))) x = Multi.ext G (push π x) := by
  unfold Multi.ext
  simp only [prob_push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_ite_eq]
  simp

lemma dev_pull (π : ∀ i, β i → α i) (A : ι → Pure α → ℝ) {x : Mixed β} (hx : Dist x)
    (i : ι) (b : β i) : dev (pull π A) x i b = dev A (push π x) i (π i b) := by
  rw [← ext_update _ hx, ← ext_update _ (push_dist π hx)]
  rw [← ext_pull π (fun σ => A i (Function.update σ i (π i b))) x]
  unfold pull
  congr 1
  funext τ
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

lemma pay_pull (π : ∀ i, β i → α i) (A : ι → Pure α → ℝ) (x : Mixed β) (i : ι) :
    pay (pull π A) x i = pay A (push π x) i := by
  rw [pay_eq_ext, pay_eq_ext]; exact ext_pull π (A i) x

lemma supp_push (π : ∀ i, β i → α i) {x : Mixed β} (_hx : Dist x) (i : ι) :
    suppSize (push π x i) ≤ suppSize (x i) := by
  unfold suppSize
  calc (univ.filter fun a => 0 < push π x i a).card
      ≤ ((univ.filter fun b => 0 < x i b).image (π i)).card := by
        refine card_le_card fun a ha => ?_
        have ha := (mem_filter.mp ha).2
        unfold push at ha
        have h0 : ∑ b ∈ univ.filter (fun b => π i b = a), (0 : ℝ) <
            ∑ b ∈ univ.filter (fun b => π i b = a), x i b := by rw [sum_const_zero]; exact ha
        obtain ⟨b, hb, hpos⟩ := exists_lt_of_sum_lt h0
        exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hpos⟩, (mem_filter.mp hb).2⟩
    _ ≤ _ := card_image_le

end Lemmata.RelativeNash.Multi

namespace Lemmata.RelativeNash.Multi
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- Approximate equilibria of the duplicated game push forward. -/
lemma hyb_push (π : ∀ i, β i → α i) (hπ : ∀ i, Function.Surjective (π i))
    (A : ι → Pure α → ℝ) {ε δ : ℝ} {x : Mixed β} (hx : HybANE ε δ (pull π A) x) :
    HybANE ε δ A (push π x) := by
  refine ⟨push_dist π hx.1, fun i a => ?_⟩
  obtain ⟨b, rfl⟩ := hπ i a
  have := hx.2 i b
  rwa [dev_pull π A hx.1, pay_pull] at this

/-- A surjection onto any nonempty type with at most `n` elements. -/
lemma exists_surj {γ : Type} [Fintype γ] [Nonempty γ] {n : ℕ} (hn : Fintype.card γ ≤ n) :
    ∃ f : Fin n → γ, Function.Surjective f := by
  classical
  have hc : 0 < Fintype.card γ := Fintype.card_pos
  let e := Fintype.equivFin γ
  refine ⟨fun j => e.symm (if h : j.val < Fintype.card γ then ⟨j.val, h⟩ else ⟨0, hc⟩), ?_⟩
  intro c
  refine ⟨⟨(e c).val, lt_of_lt_of_le (e c).2 hn⟩, ?_⟩
  simp [(e c).2]

end Lemmata.RelativeNash.Multi
