module

public import Lemmata.RelativeNash.Empirical

@[expose] public section

/-!
# The monitor game of Section 6 and Appendix D

Players: `none` is player one, `some none` is player two, `some (some r)` is
monitor `r`. Player one picks a label and a local action, player two picks a
regular action (label and local action) or guards a label, and each monitor picks
a set of at most `m r` labels. A label is open if no monitor picks it.

The payoffs of the first two players are the unscaled payoffs of the paper divided
by eight. This file computes all expected payoffs and deviation payoffs in closed
form. The analysis is in `MonitorLower.lean`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.MonitorGame
open Finset Lemmata.RelativeNash.Multi

abbrev Role (s : ℕ) := Option (Option (Fin s))
abbrev A1 (L h : ℕ) := Fin L × Fin h
abbrev A2 (L h : ℕ) := (Fin L × Fin h) ⊕ Fin L
abbrev MSet (L m : ℕ) := {S : Finset (Fin L) // S.card ≤ m}

abbrev Masks (s L : ℕ) (m : Fin s → ℕ) := (r : Fin s) → MSet L (m r)

abbrev Act (s L h : ℕ) (m : Fin s → ℕ) : Role s → Type
  | none => A1 L h
  | some none => A2 L h
  | some (some r) => MSet L (m r)

instance instFintypeAct (s L h : ℕ) (m : Fin s → ℕ) : ∀ i, Fintype (Act s L h m i)
  | none => inferInstanceAs (Fintype (A1 L h))
  | some none => inferInstanceAs (Fintype (A2 L h))
  | some (some r) => inferInstanceAs (Fintype (MSet L (m r)))

instance instDecEqAct (s L h : ℕ) (m : Fin s → ℕ) : ∀ i, DecidableEq (Act s L h m i)
  | none => inferInstanceAs (DecidableEq (A1 L h))
  | some none => inferInstanceAs (DecidableEq (A2 L h))
  | some (some r) => inferInstanceAs (DecidableEq (MSet L (m r)))

variable {s L h : ℕ} {m : Fin s → ℕ}

/-- Assemble a profile from its three components. -/
def join (a1 : A1 L h) (a2 : A2 L h) (ms : Masks s L m) : Pure (Act s L h m)
  | none => a1
  | some none => a2
  | some (some r) => ms r

def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

def Opn (ms : Masks s L m) (i : Fin L) : Prop := ∀ r, i ∉ (ms r).1

instance (ms : Masks s L m) (i : Fin L) : Decidable (Opn ms i) := by
  unfold Opn; infer_instance

/-- Missed by the monitors with index below `t`. -/
def Miss (ms : Masks s L m) (t : ℕ) (i : Fin L) : Prop :=
  ∀ r : Fin s, r.val < t → i ∉ (ms r).1

instance (ms : Masks s L m) (t : ℕ) (i : Fin L) : Decidable (Miss ms t i) := by
  unfold Miss; infer_instance

variable (a : ℝ) (F : Fin h → Fin h → ℝ)

/-- The local part of player one's payoff against a second action, at label `i` and
local action `c`. -/
def loc1 (i : Fin L) (c : Fin h) : A2 L h → ℝ
  | Sum.inl b => ind (b.1 = i) * F c b.2
  | Sum.inr _ => 0

/-- Unscaled payoff of player one. -/
def U1 (a1 : A1 L h) (a2 : A2 L h) (ms : Masks s L m) : ℝ :=
  ind (Opn ms a1.1) * (a + loc1 F a1.1 a1.2 a2)

/-- Unscaled payoff of player two. -/
def U2 (a1 : A1 L h) : A2 L h → (Masks s L m) → ℝ
  | Sum.inl b, ms => ind (Opn ms b.1) * (a + ind (a1.1 = b.1) * (1 - F a1.2 b.2))
  | Sum.inr g, ms => 8 * ind (g = a1.1) * ind (Opn ms g)

/-- Payoff of monitor `r`: a guard match that `r` catches first. -/
def UM (r : Fin s) (a1 : A1 L h) : A2 L h → (Masks s L m) → ℝ
  | Sum.inl _, _ => 0
  | Sum.inr g, ms => ind (g = a1.1) * ind (g ∈ (ms r).1) * ind (Miss ms r.val g)

/-- The monitor game. -/
def game : (i : Role s) → Pure (Act s L h m) → ℝ
  | none => fun σ => U1 a F (σ none) (σ (some none)) (fun r => σ (some (some r))) / 8
  | some none => fun σ => U2 a F (σ none) (σ (some none)) (fun r => σ (some (some r))) / 8
  | some (some r) => fun σ => UM r (σ none) (σ (some none)) (fun r => σ (some (some r)))

lemma game_one (a1 : A1 L h) (a2 : A2 L h) (ms : Masks s L m) :
    game a F none (join a1 a2 ms) = U1 a F a1 a2 ms / 8 := rfl
lemma game_two (a1 : A1 L h) (a2 : A2 L h) (ms : Masks s L m) :
    game a F (some none) (join a1 a2 ms) = U2 a F a1 a2 ms / 8 := rfl
lemma game_mon (r : Fin s) (a1 : A1 L h) (a2 : A2 L h) (ms : Masks s L m) :
    game a F (some (some r)) (join a1 a2 ms) = UM r a1 a2 ms := rfl

/-! ## Sums over profiles -/

lemma sum_profiles (f : Pure (Act s L h m) → ℝ) :
    ∑ σ, f σ = ∑ a1 : A1 L h, ∑ a2 : A2 L h, ∑ ms : Masks s L m, f (join a1 a2 ms) := by
  rw [← (Equiv.piOptionEquivProd (β := Act s L h m)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a1 _ => ?_
  rw [← (Equiv.piOptionEquivProd (β := fun o : Option (Fin s) => Act s L h m (some o))).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a2 _ => sum_congr rfl fun ms _ => ?_
  congr 1
  funext i
  rcases i with _ | _ | r <;> rfl

variable (y : Mixed (Act s L h m))

/-- Weight of a profile of monitor sets. -/
def w (ms : Masks s L m) : ℝ := ∏ r, y (some (some r)) (ms r)

lemma prob_join (a1 : A1 L h) (a2 : A2 L h) (ms : Masks s L m) :
    prob y (join a1 a2 ms) = y none a1 * (y (some none) a2 * w y ms) := by
  unfold prob w
  rw [Fintype.prod_option, Fintype.prod_option]
  rfl

lemma ext_join (G : Pure (Act s L h m) → ℝ) :
    Multi.ext G y = ∑ a1, ∑ a2, ∑ ms, y none a1 * (y (some none) a2 * w y ms) * G (join a1 a2 ms) := by
  unfold Multi.ext
  rw [sum_profiles]
  simp only [prob_join]

variable {y}

lemma w_nonneg (hy : Dist y) (ms : Masks s L m) : 0 ≤ w y ms :=
  prod_nonneg fun _ _ => (hy _).1 _

lemma sum_w (hy : Dist y) : ∑ ms : Masks s L m, w y ms = 1 := by
  unfold w
  rw [← Fintype.prod_sum (κ := fun r => MSet L (m r)) (fun r (S : MSet L (m r)) => y (some (some r)) S)]
  exact prod_eq_one fun r _ => (hy (some (some r))).2

lemma update_one (a1 : A1 L h) (c : Act s L h m none) (a2 : A2 L h) (ms : Masks s L m) :
    Function.update (join a1 a2 ms) none c = join (m := m) c a2 ms := by
  funext i
  rcases i with _ | _ | r
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma update_two (a1 : A1 L h) (a2 : A2 L h) (c : Act s L h m (some none))
    (ms : Masks s L m) :
    Function.update (join a1 a2 ms) (some none) c = join (m := m) a1 c ms := by
  funext i
  rcases i with _ | _ | r
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma update_mon (a1 : A1 L h) (a2 : A2 L h) (ms : Masks s L m) (r : Fin s)
    (S : Act s L h m (some (some r))) :
    Function.update (join a1 a2 ms) (some (some r)) S = join a1 a2 (Function.update ms r S) := by
  funext i
  rcases i with _ | _ | r'
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases hr : r' = r
    · subst hr; rw [Function.update_self]; simp only [join]; exact (Function.update_self (f := ms) r' S).symm
    · rw [Function.update_of_ne (by simpa using hr)]
      simp only [join]; exact (Function.update_of_ne hr S ms).symm

/-! ## Label statistics -/

variable (y)

def p (i : Fin L) : ℝ := ∑ c, y none (i, c)
def q (i : Fin L) : ℝ := ∑ c, y (some none) (Sum.inl (i, c))
def d (i : Fin L) : ℝ := y (some none) (Sum.inr i)
def o (i : Fin L) : ℝ := ∑ ms, w y ms * ind (Opn ms i)
def e (t : ℕ) (i : Fin L) : ℝ := ∑ ms, w y ms * ind (Miss ms t i)
/-- Probability of a guard match missed by the monitors below `t`. -/
def M (t : ℕ) : ℝ := ∑ i, d y i * p y i * e y t i

/-- Unscaled deviation payoffs. -/
def D1 (i : Fin L) (c : Fin h) : ℝ := o y i * (a + ∑ c', y (some none) (Sum.inl (i, c')) * F c c')
def D2 : A2 L h → ℝ
  | Sum.inl (i, c') => o y i * (a + ∑ c, y none (i, c) * (1 - F c c'))
  | Sum.inr g => 8 * p y g * o y g

variable {y}

lemma sum_A2 (f : A2 L h → ℝ) :
    ∑ a2, f a2 = ∑ i, ∑ c, f (Sum.inl (i, c)) + ∑ g, f (Sum.inr g) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]

lemma sum_out {X : Type} [Fintype X] {f : X → ℝ} (hf : ∑ x, f x = 1) (g : ℝ) :
    ∑ x, f x * g = g := by rw [← sum_mul, hf, one_mul]

lemma loc1_avg (hy : Dist y) (i : Fin L) (c : Fin h) :
    ∑ a2, y (some none) a2 * (a + loc1 F i c a2) =
      a + ∑ c', y (some none) (Sum.inl (i, c')) * F c c' := by
  have h2 : (∑ a2 : A2 L h, y (some none) a2) = 1 := (hy (some none)).2
  simp only [mul_add, sum_add_distrib, ← sum_mul, h2, one_mul]
  congr 1
  rw [sum_A2]
  simp only [loc1, mul_zero, sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp [ind]
  · intro j _ hj
    simp [ind, hj]
  · simp

lemma dev_one (hy : Dist y) (c1 : Act s L h m none) :
    dev (game a F) y none c1 = D1 a F y (c1 : A1 L h).1 (c1 : A1 L h).2 / 8 := by
  rw [← ext_update _ hy, ext_join]
  simp only [update_one, game_one]
  have key : ∀ a1 : A1 L h, ∑ a2 : A2 L h, ∑ ms : Masks s L m,
      y none a1 * (y (some none) a2 * w y ms) * (U1 a F c1 a2 ms / 8) =
      y none a1 * ∑ a2, ∑ ms, y (some none) a2 * w y ms * (U1 a F c1 a2 ms / 8) := by
    intro a1; rw [mul_sum]; refine sum_congr rfl fun a2 _ => ?_; rw [mul_sum]
    exact sum_congr rfl fun ms _ => by ring
  rw [sum_congr rfl fun a1 _ => key a1, sum_out (hy none).2]
  unfold U1 D1 o
  rw [← loc1_avg (hy := hy), sum_mul_sum, sum_div, sum_comm]
  refine sum_congr rfl fun a2 _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun ms _ => by ring

lemma factor3 (u v : ℝ) (X : (Masks s L m) → ℝ) :
    ∑ ms, u * (v * w y ms) * X ms = u * v * ∑ ms, w y ms * X ms := by
  rw [mul_sum]; exact sum_congr rfl fun ms _ => by ring

lemma ext_join' (G : Pure (Act s L h m) → ℝ) :
    Multi.ext G y = ∑ a1, ∑ a2, y none a1 * y (some none) a2 *
      ∑ ms, w y ms * G (join a1 a2 ms) := by
  rw [ext_join]; simp only [factor3]

/-- Summing a function of player one's label against its label indicator. -/
lemma sum_lab (g : Fin L) (X : Fin h → ℝ) :
    ∑ a1 : A1 L h, y none a1 * (ind (g = a1.1) * X a1.2) = ∑ c, y none (g, c) * X c := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
  · simp [ind]
  · intro j _ hj
    have : g ≠ j := fun h => hj h.symm
    simp [ind, this]
  · simp

lemma sum_lab' (g : Fin L) (X : ℝ) :
    ∑ a1 : A1 L h, y none a1 * (ind (g = a1.1) * X) = p y g * X := by
  rw [sum_lab g (fun _ => X), p, sum_mul]

lemma dev_two (hy : Dist y) (c2 : Act s L h m (some none)) :
    dev (game a F) y (some none) c2 = D2 a F y (c2 : A2 L h) / 8 := by
  rw [← ext_update _ hy, ext_join']
  simp only [update_two, game_two]
  have key : ∀ a1 : A1 L h, ∑ a2 : A2 L h, y none a1 * y (some none) a2 *
      ∑ ms, w y ms * (U2 a F a1 c2 ms / 8) =
      y none a1 * ∑ ms, w y ms * (U2 a F a1 c2 ms / 8) := by
    intro a1
    simp only [mul_comm (y none a1), mul_assoc]
    rw [sum_out (hy (some none)).2]
  rw [sum_congr rfl fun a1 _ => key a1]
  rcases hc : (c2 : A2 L h) with ⟨i, c'⟩ | g
  · have hc' : c2 = Sum.inl (i, c') := hc
    subst hc'
    have inner : ∀ a1 : A1 L h, ∑ ms, w y ms * (U2 a F a1 (Sum.inl (i, c')) ms / 8) =
        o y i * (a + ind (a1.1 = i) * (1 - F a1.2 c')) / 8 := by
      intro a1; simp only [U2, o]; rw [sum_mul, sum_div]
      exact sum_congr rfl fun ms _ => by ring
    simp only [inner, D2]
    have : ∀ a1 : A1 L h, y none a1 * (o y i * (a + ind (a1.1 = i) * (1 - F a1.2 c')) / 8) =
        o y i / 8 * (y none a1 * a) + o y i / 8 * (y none a1 * (ind (i = a1.1) * (1 - F a1.2 c'))) := by
      intro a1
      have : ind (a1.1 = i) = ind (i = a1.1) := by unfold ind; simp only [eq_comm]
      rw [this]; ring
    rw [sum_congr rfl fun a1 _ => this a1, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_lab i (fun c => 1 - F c c'), sum_out (hy none).2]
    ring
  · have hc' : c2 = Sum.inr g := hc
    subst hc'
    have inner : ∀ a1 : A1 L h, ∑ ms, w y ms * (U2 a F a1 (Sum.inr g) ms / 8) =
        ind (g = a1.1) * o y g := by
      intro a1; simp only [U2, o]; rw [mul_sum]
      exact sum_congr rfl fun ms _ => by ring
    simp only [inner, D2, sum_lab']
    ring

lemma dev_mon (hy : Dist y) (r : Fin s) (S : Act s L h m (some (some r))) :
    dev (game a F) y (some (some r)) S =
      ∑ g, d y g * p y g * (ind (g ∈ (S : MSet L (m r)).1) * e y r.val g) := by
  rw [← ext_update _ hy, ext_join']
  simp only [update_mon, game_mon]
  have hmiss : ∀ (ms : Masks s L m) (g : Fin L),
      ind (Miss (Function.update ms r S) r.val g) = ind (Miss ms r.val g) := by
    intro ms g
    have : Miss (Function.update ms r S) r.val g ↔ Miss ms r.val g := by
      unfold Miss
      refine forall_congr' fun r' => imp_congr_right fun hr => ?_
      rw [Function.update_of_ne (Fin.ne_of_lt hr)]
    unfold ind; simp only [this]
  have inner : ∀ (a1 : A1 L h) (a2 : A2 L h), ∑ ms, w y ms * UM r a1 a2 (Function.update ms r S) =
      match a2 with
      | Sum.inl _ => 0
      | Sum.inr g => ind (g = a1.1) * (ind (g ∈ (S : MSet L (m r)).1) * e y r.val g) := by
    intro a1 a2
    rcases a2 with b | g
    · simp [UM]
    · simp only [UM, Function.update_self, hmiss, e]
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun ms _ => by ring
  simp only [inner]
  have : ∀ a1 : A1 L h, ∑ a2 : A2 L h, y none a1 * y (some none) a2 * (match a2 with
      | Sum.inl _ => 0
      | Sum.inr g => ind (g = a1.1) * (ind (g ∈ (S : MSet L (m r)).1) * e y r.val g)) =
      ∑ g, d y g * (y none a1 * (ind (g = a1.1) * (ind (g ∈ (S : MSet L (m r)).1) * e y r.val g))) := by
    intro a1
    rw [sum_A2]; simp only [mul_zero, sum_const_zero, zero_add, d]
    exact sum_congr rfl fun g _ => by ring
  rw [sum_congr rfl fun a1 _ => this a1, sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum, sum_lab']
  ring

lemma ind_miss_succ (ms : Masks s L m) (r : Fin s) (g : Fin L) :
    ind (g ∈ (ms r).1) * ind (Miss ms r.val g) =
      ind (Miss ms r.val g) - ind (Miss ms (r.val + 1) g) := by
  unfold ind Miss
  by_cases hg : g ∈ (ms r).1
  · have : ¬ ∀ r' : Fin s, r'.val < r.val + 1 → g ∉ (ms r').1 :=
      fun h => h r (Nat.lt_succ_self _) hg
    simp only [hg, ite_true, this, ite_false, one_mul, sub_zero]
  · have : (∀ r' : Fin s, r'.val < r.val + 1 → g ∉ (ms r').1) ↔
        (∀ r' : Fin s, r'.val < r.val → g ∉ (ms r').1) := by
      constructor
      · exact fun h r' hr => h r' (Nat.lt_succ_of_lt hr)
      · intro h r' hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | hr
        · exact h r' hr
        · have : r' = r := Fin.ext hr
          subst this; exact hg
    simp only [hg, ite_false, zero_mul, this, sub_self]

lemma pay_mon (r : Fin s) :
    pay (game a F) y (some (some r)) = M y r.val - M y (r.val + 1) := by
  rw [pay_eq_ext, ext_join']
  simp only [game_mon]
  have inner : ∀ (a1 : A1 L h) (a2 : A2 L h), ∑ ms, w y ms * UM r a1 a2 ms =
      match a2 with
      | Sum.inl _ => 0
      | Sum.inr g => ind (g = a1.1) * (e y r.val g - e y (r.val + 1) g) := by
    intro a1 a2
    rcases a2 with b | g
    · simp [UM]
    · simp only [UM, e]
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun ms _ => ?_
      rw [mul_assoc (ind _), ind_miss_succ]; ring
  simp only [inner]
  have : ∀ a1 : A1 L h, ∑ a2 : A2 L h, y none a1 * y (some none) a2 * (match a2 with
      | Sum.inl _ => 0
      | Sum.inr g => ind (g = a1.1) * (e y r.val g - e y (r.val + 1) g)) =
      ∑ g, d y g * (y none a1 * (ind (g = a1.1) * (e y r.val g - e y (r.val + 1) g))) := by
    intro a1
    rw [sum_A2]; simp only [mul_zero, sum_const_zero, zero_add, d]
    exact sum_congr rfl fun g _ => by ring
  rw [sum_congr rfl fun a1 _ => this a1, sum_comm]
  unfold M
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum, sum_lab']
  ring

/-! ## Basic facts about the label statistics -/

lemma o_nonneg (hy : Dist y) (i : Fin L) : 0 ≤ o y i :=
  sum_nonneg fun ms _ => mul_nonneg (w_nonneg hy ms) (ind_nonneg _)

lemma o_le_one (hy : Dist y) (i : Fin L) : o y i ≤ 1 := by
  calc o y i ≤ ∑ ms, w y ms * 1 :=
        sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left (ind_le_one _) (w_nonneg hy ms)
    _ = 1 := by simp only [mul_one, sum_w hy]

lemma e_nonneg (hy : Dist y) (t : ℕ) (i : Fin L) : 0 ≤ e y t i :=
  sum_nonneg fun ms _ => mul_nonneg (w_nonneg hy ms) (ind_nonneg _)

lemma e_le_one (hy : Dist y) (t : ℕ) (i : Fin L) : e y t i ≤ 1 := by
  calc e y t i ≤ ∑ ms, w y ms * 1 :=
        sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left (ind_le_one _) (w_nonneg hy ms)
    _ = 1 := by simp only [mul_one, sum_w hy]

lemma e_s (i : Fin L) : e y s i = o y i := by
  unfold e o
  refine sum_congr rfl fun ms _ => ?_
  have : Miss ms s i ↔ Opn ms i := ⟨fun h r => h r r.2, fun h r _ => h r⟩
  unfold ind; simp only [this]

lemma e_zero (hy : Dist y) (i : Fin L) : e y 0 i = 1 := by
  unfold e
  have : ∀ ms : Masks s L m, ind (Miss ms 0 i) = 1 := fun ms => by
    unfold ind Miss; simp
  simp only [this, mul_one, sum_w hy]

lemma p_nonneg (hy : Dist y) (i : Fin L) : 0 ≤ p y i := sum_nonneg fun _ _ => (hy none).1 _
lemma q_nonneg (hy : Dist y) (i : Fin L) : 0 ≤ q y i :=
  sum_nonneg fun _ _ => (hy (some none)).1 _
lemma d_nonneg (hy : Dist y) (i : Fin L) : 0 ≤ d y i := (hy (some none)).1 _

lemma sum_p (hy : Dist y) : ∑ i, p y i = 1 := by
  unfold p; rw [← Fintype.sum_prod_type (f := fun ic : A1 L h => y none ic)]; exact (hy none).2

lemma sum_qd (hy : Dist y) : ∑ i, q y i + ∑ i, d y i = 1 := by
  unfold q d; rw [← sum_A2 (fun a2 => y (some none) a2)]; exact (hy (some none)).2

lemma M_nonneg (hy : Dist y) (t : ℕ) : 0 ≤ M y t :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (d_nonneg hy i) (p_nonneg hy i)) (e_nonneg hy t i)

/-- At least `L - ∑ r, m r` labels are open in every realization. -/
lemma sum_o (hy : Dist y) : (L : ℝ) - (∑ r, (m r : ℝ)) ≤ ∑ i, o y i := by
  have hpt : ∀ ms : Masks s L m, (L : ℝ) - (∑ r, (m r : ℝ)) ≤ ∑ i, ind (Opn ms i) := by
    intro ms
    have h1 : ∀ i, 1 - ∑ r, ind (i ∈ (ms r).1) ≤ ind (Opn ms i) := by
      intro i
      by_cases hi : Opn ms i
      · have : ∑ r, ind (i ∈ (ms r).1) = 0 :=
          sum_eq_zero fun r _ => by unfold ind; simp [hi r]
        rw [this]; unfold ind; simp [hi]
      · unfold Opn at hi; push Not at hi
        obtain ⟨r, hr⟩ := hi
        have : 1 ≤ ∑ r, ind (i ∈ (ms r).1) := by
          have := Finset.single_le_sum (fun r (_ : r ∈ univ) => ind_nonneg (i ∈ (ms r).1))
            (mem_univ r)
          unfold ind at this ⊢; simpa [hr] using this
        linarith [ind_nonneg (Opn ms i)]
    have h2 : ∑ i : Fin L, ∑ r, ind (i ∈ (ms r).1) ≤ (∑ r, (m r : ℝ)) := by
      rw [sum_comm]
      have : ∀ r, ∑ i : Fin L, ind (i ∈ (ms r).1) ≤ (m r : ℝ) := by
        intro r
        have : ∑ i : Fin L, ind (i ∈ (ms r).1) = ((ms r).1.card : ℝ) := by
          unfold ind; rw [Finset.sum_boole]; simp
        rw [this]; exact_mod_cast (ms r).2
      exact sum_le_sum fun r _ => this r

    calc (L : ℝ) - (∑ r, (m r : ℝ)) ≤ ∑ i : Fin L, (1 - ∑ r, ind (i ∈ (ms r).1)) := by
          rw [sum_sub_distrib]; simp; linarith
      _ ≤ _ := sum_le_sum fun i _ => h1 i
  unfold o
  rw [sum_comm]
  calc (L : ℝ) - (∑ r, (m r : ℝ)) = ∑ ms, w y ms * ((L : ℝ) - (∑ r, (m r : ℝ))) := by rw [← sum_mul, sum_w hy, one_mul]
    _ ≤ ∑ ms, w y ms * ∑ i, ind (Opn ms i) :=
        sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left (hpt ms) (w_nonneg hy ms)
    _ = _ := by simp only [mul_sum]

end Lemmata.RelativeNash.MonitorGame
