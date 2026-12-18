module

public import Lemmata.BoundedIndependence.Paper.Info
public import Lemmata.BoundedIndependence.LPPCP.Frontier.Information
public import Mathlib

/-!
# The local information obstruction (Lemma 7.3 of the companion paper)

On the full Boolean cube, a nonnegative combination of signed local experiments whose four-point
differences are bounded below at every position needs many terms. The proof runs the experiment
on disjoint inputs built from uniform owner bits and data bits, bounds the information of each
data bit from below by squared Hellinger distances through the four-point inequality, and sums
the information over the positions.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real

namespace Paper.Obstruction

variable {n : ℕ}

/-! ### Owners and data -/

/-- The left input: the data bits at the positions owned by the left side. -/
def xs (d v : Fin n → Bool) : Fin n → Bool := fun k => d k && v k
/-- The right input. -/
def ys (d v : Fin n → Bool) : Fin n → Bool := fun k => !d k && v k

/-- Merge two data vectors along the owners. -/
def merge (d v v' : Fin n → Bool) : Fin n → Bool := fun k => if d k then v k else v' k

lemma xs_merge (d v v' : Fin n → Bool) : xs d (merge d v v') = xs d v := by
  funext k; simp only [xs, merge]; cases d k <;> simp

lemma ys_merge (d v v' : Fin n → Bool) : ys d (merge d v v') = ys d v' := by
  funext k; simp only [ys, merge]; cases d k <;> simp

lemma card_cube : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by simp

/-- **Independence of the two sides.** -/
theorem indep (d : Fin n → Bool) (F G : (Fin n → Bool) → ℝ) :
    (∑ v, F (xs d v) * G (ys d v)) * 2^n = (∑ v, F (xs d v)) * (∑ v, G (ys d v)) := by
  let φ : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
    fun q => (merge d q.1 q.2, merge d q.2 q.1)
  have hφ : Function.Involutive φ := by
    rintro ⟨v, v'⟩
    simp only [φ, Prod.mk.injEq]
    constructor <;> funext k <;> simp only [merge] <;> cases d k <;> simp
  have h1 : (∑ v, F (xs d v)) * (∑ v, G (ys d v)) =
      ∑ q : (Fin n → Bool) × (Fin n → Bool), F (xs d (φ q).1) * G (ys d (φ q).1) := by
    rw [sum_mul_sum, ← Finset.univ_product_univ, sum_product]
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    simp only [φ, xs_merge, ys_merge]
  have h2 : ∑ q : (Fin n → Bool) × (Fin n → Bool), F (xs d (φ q).1) * G (ys d (φ q).1) =
      ∑ q : (Fin n → Bool) × (Fin n → Bool), F (xs d q.1) * G (ys d q.1) :=
    Equiv.sum_comp hφ.toPerm (fun q => F (xs d q.1) * G (ys d q.1))
  rw [h1, h2, ← Finset.univ_product_univ, sum_product]
  simp only [sum_const, card_univ, nsmul_eq_mul, card_cube]
  rw [Finset.sum_mul]; exact sum_congr rfl fun v _ => by ring

/-- Flip one bit. -/
def flip (i : Fin n) (v : Fin n → Bool) : Fin n → Bool := Function.update v i (!v i)

lemma flip_involutive (i : Fin n) : Function.Involutive (flip i) := by
  intro v; funext k; by_cases h : k = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

/-- Conditioning on one bit is averaging over the inserted bit. -/
theorem marg_update (f : (Fin n → Bool) → ℝ) (i : Fin n) (b : Bool) :
    Info.marg f i b * 2 = ∑ v, f (Function.update v i b) := by
  have hsplit : ∑ v, f (Function.update v i b) =
      (∑ v, if v i = b then f v else 0) + ∑ v, if v i = b then 0 else f (flip i v) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
    by_cases h : v i = b
    · rw [if_pos h, if_pos h, add_zero, ← h, Function.update_eq_self]
    · have hf : Function.update v i b = flip i v := by
        simp only [flip]; congr 1; cases hv : v i <;> cases b <;> simp_all
      rw [if_neg h, if_neg h, zero_add, hf]
  have hflip : (∑ v, if v i = b then 0 else f (flip i v)) = ∑ v, if v i = b then f v else 0 := by
    symm
    rw [← Equiv.sum_comp (flip_involutive i).toPerm (fun v => if v i = b then f v else 0)]
    refine sum_congr rfl fun v _ => ?_
    change (if flip i v i = b then f (flip i v) else 0) = _
    have : flip i v i = !v i := by simp [flip]
    simp only [this]; cases v i <;> cases b <;> simp
  rw [hsplit, hflip, Info.marg]; ring

lemma xs_update_left {d : Fin n → Bool} {i : Fin n} (hd : d i = true) (v : Fin n → Bool) (b : Bool) :
    xs d (Function.update v i b) = Function.update (xs d v) i b := by
  funext k; by_cases h : k = i
  · subst h; simp [xs, hd]
  · simp [xs, Function.update_of_ne h]

lemma ys_update_left {d : Fin n → Bool} {i : Fin n} (hd : d i = true) (v : Fin n → Bool) (b : Bool) :
    ys d (Function.update v i b) = Function.update (ys d v) i false := by
  funext k; by_cases h : k = i
  · subst h; simp [ys, hd]
  · simp [ys, Function.update_of_ne h]

lemma xs_update_right {d : Fin n → Bool} {i : Fin n} (hd : d i = false) (v : Fin n → Bool)
    (b : Bool) : xs d (Function.update v i b) = Function.update (xs d v) i false := by
  funext k; by_cases h : k = i
  · subst h; simp [xs, hd]
  · simp [xs, Function.update_of_ne h]

lemma ys_update_right {d : Fin n → Bool} {i : Fin n} (hd : d i = false) (v : Fin n → Bool)
    (b : Bool) : ys d (Function.update v i b) = Function.update (ys d v) i b := by
  funext k; by_cases h : k = i
  · subst h; simp [ys, hd]
  · simp [ys, Function.update_of_ne h]

lemma xs_flip (d v : Fin n → Bool) (i : Fin n) (a : Bool) :
    Function.update (xs (flip i d) v) i a = Function.update (xs d v) i a := by
  funext k; by_cases h : k = i
  · subst h; simp
  · simp [xs, flip, Function.update_of_ne h]

lemma ys_flip (d v : Fin n → Bool) (i : Fin n) (a : Bool) :
    Function.update (ys (flip i d) v) i a = Function.update (ys d v) i a := by
  funext k; by_cases h : k = i
  · subst h; simp
  · simp [ys, flip, Function.update_of_ne h]

lemma disjoint_xs_ys (d v : Fin n → Bool) (k : Fin n) : ¬(xs d v k = true ∧ ys d v k = true) := by
  simp only [xs, ys]; cases d k <;> simp

/-! ### The experiment -/

section Experiment
variable {r p : ℕ} (A B : Fin r → (Fin n → Bool) → ℝ) (w : Fin r → (Fin n → Bool) → Fin p → ℝ)
  (z : Fin r → Fin p → (Fin n → Bool) → Bool) (K : ℝ)

/-- The signed experiment of a multiplier `l`. -/
def term (l : Fin r) (x y : Fin n → Bool) : ℝ :=
  A l x * B l y * ∑ j, w l x j * LPPCP.bit (z l j y)

/-- The total signed experiment. -/
def U (x y : Fin n → Bool) : ℝ := ∑ l, term A B w z l x y

/-- The emission probability of a non-null label `(l, j, s)`. -/
def emit (x y : Fin n → Bool) (t : Fin r × Fin p × Bool) : ℝ :=
  A t.1 x * w t.1 x t.2.1 * B t.1 y * (if z t.1 t.2.1 y = t.2.2 then 1 else 0) / K

/-- The output kernel for owners `d`: a label, or the null label with the remaining mass. -/
def kern (d v : Fin n → Bool) : Option (Fin r × Fin p × Bool) → ℝ
  | none => 1 - ∑ t, emit A B w z K (xs d v) (ys d v) t
  | some t => emit A B w z K (xs d v) (ys d v) t

/-- The averaged left factor, with bit `a` inserted at `i`. -/
def α (d : Fin n → Bool) (i : Fin n) (l : Fin r) (a : Bool) (j : Fin p) : ℝ :=
  (∑ v, A l (Function.update (xs d v) i a) * w l (Function.update (xs d v) i a) j) / 2^n

/-- The averaged right factor, with bit `b` inserted at `i`. -/
def β (d : Fin n → Bool) (i : Fin n) (l : Fin r) (b : Bool) (j : Fin p) (s : Bool) : ℝ :=
  (∑ v, B l (Function.update (ys d v) i b) *
    (if z l j (Function.update (ys d v) i b) = s then 1 else 0)) / 2^n

lemma bit_split (s : Bool) : LPPCP.bit s = ∑ s', LPPCP.bit s' * (if s = s' then 1 else 0) := by
  cases s <;> simp

/-- The averaged experiment factors into the two sides. -/
lemma avg_term (d : Fin n → Bool) (i : Fin n) (l : Fin r) (a b : Bool) :
    (∑ v, term A B w z l (Function.update (xs d v) i a) (Function.update (ys d v) i b)) / 2^n =
      ∑ j, ∑ s, LPPCP.bit s * α A w d i l a j * β B z d i l b j s := by
  have hpow : (0:ℝ) < 2^n := by positivity
  have hterm (v : Fin n → Bool) : term A B w z l (Function.update (xs d v) i a)
      (Function.update (ys d v) i b) = ∑ j, ∑ s, LPPCP.bit s *
        ((A l (Function.update (xs d v) i a) * w l (Function.update (xs d v) i a) j) *
        (B l (Function.update (ys d v) i b) *
          (if z l j (Function.update (ys d v) i b) = s then 1 else 0))) := by
    simp only [term, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [bit_split (z l j (Function.update (ys d v) i b)), mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => by ring
  have hind (j : Fin p) (s : Bool) :
      (∑ v, (A l (Function.update (xs d v) i a) * w l (Function.update (xs d v) i a) j) *
        (B l (Function.update (ys d v) i b) *
          (if z l j (Function.update (ys d v) i b) = s then 1 else 0))) / 2^n =
      α A w d i l a j * β B z d i l b j s := by
    have hi := indep d (fun x => A l (Function.update x i a) * w l (Function.update x i a) j)
      (fun y => B l (Function.update y i b) * (if z l j (Function.update y i b) = s then 1 else 0))
    simp only [α, β]
    rw [div_mul_div_comm, ← hi]; field_simp
  calc (∑ v, term A B w z l (Function.update (xs d v) i a) (Function.update (ys d v) i b)) / 2^n
      = (∑ v, ∑ j, ∑ s, LPPCP.bit s *
          ((A l (Function.update (xs d v) i a) * w l (Function.update (xs d v) i a) j) *
          (B l (Function.update (ys d v) i b) *
            (if z l j (Function.update (ys d v) i b) = s then 1 else 0)))) / 2^n := by
        simp only [hterm]
    _ = ∑ j, ∑ s, LPPCP.bit s * ((∑ v,
          (A l (Function.update (xs d v) i a) * w l (Function.update (xs d v) i a) j) *
          (B l (Function.update (ys d v) i b) *
            (if z l j (Function.update (ys d v) i b) = s then 1 else 0))) / 2^n) := by
        simp only [Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = _ := by
        simp only [hind]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

end Experiment

section Kernel
variable {r p : ℕ} {A B : Fin r → (Fin n → Bool) → ℝ} {w : Fin r → (Fin n → Bool) → Fin p → ℝ}
  {z : Fin r → Fin p → (Fin n → Bool) → Bool} {K : ℝ}

lemma emit_nn (hA : ∀ l x, 0 ≤ A l x) (hB : ∀ l y, 0 ≤ B l y) (hw : ∀ l x j, 0 ≤ w l x j)
    (hK : 0 < K) (x y : Fin n → Bool) (t : Fin r × Fin p × Bool) : 0 ≤ emit A B w z K x y t := by
  unfold emit
  apply div_nonneg _ hK.le
  refine mul_nonneg (mul_nonneg (mul_nonneg (hA _ _) (hw _ _ _)) (hB _ _)) ?_
  split_ifs <;> norm_num

lemma emit_sum (hw1 : ∀ l x, ∑ j, w l x j = 1) (x y : Fin n → Bool) :
    ∑ t, emit A B w z K x y t = (∑ l, A l x * B l y) / K := by
  simp only [emit, Fintype.sum_prod_type, ← sum_div]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have h (j : Fin p) : ∑ s : Bool, A l x * w l x j * B l y * (if z l j y = s then 1 else 0) =
      A l x * B l y * w l x j := by
    rw [Fintype.sum_bool]; cases z l j y <;> simp <;> ring
  simp only [h, ← mul_sum, hw1, mul_one]

lemma kern_nn (hA : ∀ l x, 0 ≤ A l x) (hB : ∀ l y, 0 ≤ B l y) (hw : ∀ l x j, 0 ≤ w l x j)
    (hw1 : ∀ l x, ∑ j, w l x j = 1) (hK : 0 < K)
    (hdisj : ∀ x y, (∀ k, ¬(x k = true ∧ y k = true)) → ∑ l, A l x * B l y ≤ K)
    (d v : Fin n → Bool) (t : Option (Fin r × Fin p × Bool)) : 0 ≤ kern A B w z K d v t := by
  cases t with
  | none =>
    simp only [kern, sub_nonneg, emit_sum hw1]
    rw [div_le_one hK]
    exact hdisj _ _ (disjoint_xs_ys d v)
  | some t => exact emit_nn hA hB hw hK _ _ t

lemma kern_sum (d v : Fin n → Bool) : ∑ t, kern A B w z K d v t = 1 := by
  rw [Fintype.sum_option]; simp only [kern]; ring

/-- The conditional law of a label given the data bit at a left-owned position. -/
lemma cond_left {d : Fin n → Bool} {i : Fin n} (hd : d i = true) (b : Bool) (l : Fin r)
    (j : Fin p) (s : Bool) :
    Info.cond (kern A B w z K d) i b (some (l, j, s)) = α A w d i l b j * β B z d i l false j s / K := by
  have hpow : (0:ℝ) < 2^n := by positivity
  unfold Info.cond
  rw [show 2 * Info.marg (fun v => kern A B w z K d v (some (l, j, s))) i b =
    Info.marg (fun v => kern A B w z K d v (some (l, j, s))) i b * 2 by ring, marg_update]
  simp only [kern, emit, xs_update_left hd, ys_update_left hd]
  have hi := indep d (fun x => A l (Function.update x i b) * w l (Function.update x i b) j)
    (fun y => B l (Function.update y i false) *
      (if z l j (Function.update y i false) = s then 1 else 0))
  simp only [α, β]
  have he : ∀ v : Fin n → Bool, A l (Function.update (xs d v) i b) *
      w l (Function.update (xs d v) i b) j * B l (Function.update (ys d v) i false) *
      (if z l j (Function.update (ys d v) i false) = s then 1 else 0) / K =
      (A l (Function.update (xs d v) i b) * w l (Function.update (xs d v) i b) j) *
      (B l (Function.update (ys d v) i false) *
        (if z l j (Function.update (ys d v) i false) = s then 1 else 0)) / K := fun v => by ring
  simp only [he, ← sum_div]
  have hFG := eq_div_of_mul_eq hpow.ne' hi
  rw [hFG]; ring

/-- The conditional law of a label given the data bit at a right-owned position. -/
lemma cond_right {d : Fin n → Bool} {i : Fin n} (hd : d i = false) (b : Bool) (l : Fin r)
    (j : Fin p) (s : Bool) :
    Info.cond (kern A B w z K d) i b (some (l, j, s)) = α A w d i l false j * β B z d i l b j s / K := by
  have hpow : (0:ℝ) < 2^n := by positivity
  unfold Info.cond
  rw [show 2 * Info.marg (fun v => kern A B w z K d v (some (l, j, s))) i b =
    Info.marg (fun v => kern A B w z K d v (some (l, j, s))) i b * 2 by ring, marg_update]
  simp only [kern, emit, xs_update_right hd, ys_update_right hd]
  have hi := indep d (fun x => A l (Function.update x i false) * w l (Function.update x i false) j)
    (fun y => B l (Function.update y i b) * (if z l j (Function.update y i b) = s then 1 else 0))
  simp only [α, β]
  have he : ∀ v : Fin n → Bool, A l (Function.update (xs d v) i false) *
      w l (Function.update (xs d v) i false) j * B l (Function.update (ys d v) i b) *
      (if z l j (Function.update (ys d v) i b) = s then 1 else 0) / K =
      (A l (Function.update (xs d v) i false) * w l (Function.update (xs d v) i false) j) *
      (B l (Function.update (ys d v) i b) *
        (if z l j (Function.update (ys d v) i b) = s then 1 else 0)) / K := fun v => by ring
  simp only [he, ← sum_div]
  have hFG := eq_div_of_mul_eq hpow.ne' hi
  rw [hFG]; ring

end Kernel

section Laws
variable {T : Type} [Fintype T] (κ : (Fin n → Bool) → T → ℝ)

lemma cond_eq (i : Fin n) (b : Bool) (t : T) :
    Info.cond κ i b t = (∑ v, κ (Function.update v i b) t) / 2^n := by
  unfold Info.cond
  rw [show 2 * Info.marg (fun v => κ v t) i b = Info.marg (fun v => κ v t) i b * 2 by ring,
    marg_update]

lemma law_eq (i : Fin n) :
    Info.law κ = fun t => (Info.cond κ i false t + Info.cond κ i true t)/2 := by
  funext t
  unfold Info.law Info.cond
  have h := Info.marg_sum (fun v => κ v t) i
  rw [Fintype.sum_bool] at h
  rw [← h]; ring

variable {κ}

lemma cond_nn (hκ : ∀ v t, 0 ≤ κ v t) (i : Fin n) (b : Bool) (t : T) : 0 ≤ Info.cond κ i b t := by
  rw [cond_eq]; exact div_nonneg (sum_nonneg fun v _ => hκ _ t) (by positivity)

lemma cond_sum (hκ1 : ∀ v, ∑ t, κ v t = 1) (i : Fin n) (b : Bool) :
    ∑ t, Info.cond κ i b t = 1 := by
  simp only [cond_eq, ← sum_div]
  rw [sum_comm]; simp only [hκ1, sum_const, card_univ, nsmul_eq_mul, mul_one, card_cube]
  exact div_self (by positivity)

end Laws

section Main
variable {r p : ℕ} {A B : Fin r → (Fin n → Bool) → ℝ} {w : Fin r → (Fin n → Bool) → Fin p → ℝ}
  {z : Fin r → Fin p → (Fin n → Bool) → Bool} {K : ℝ}

lemma α_nn (hA : ∀ l x, 0 ≤ A l x) (hw : ∀ l x j, 0 ≤ w l x j) (d : Fin n → Bool) (i : Fin n)
    (l : Fin r) (a : Bool) (j : Fin p) : 0 ≤ α A w d i l a j :=
  div_nonneg (sum_nonneg fun v _ => mul_nonneg (hA _ _) (hw _ _ _)) (by positivity)

lemma β_nn (hB : ∀ l y, 0 ≤ B l y) (d : Fin n → Bool) (i : Fin n) (l : Fin r) (b : Bool)
    (j : Fin p) (s : Bool) : 0 ≤ β B z d i l b j s :=
  div_nonneg (sum_nonneg fun v _ => mul_nonneg (hB _ _) (by split_ifs <;> norm_num))
    (by positivity)

lemma α_flip (d : Fin n → Bool) (i : Fin n) (l : Fin r) (a : Bool) (j : Fin p) :
    α A w (flip i d) i l a j = α A w d i l a j := by
  simp only [α, xs_flip]

lemma β_flip (d : Fin n → Bool) (i : Fin n) (l : Fin r) (b : Bool) (j : Fin p) (s : Bool) :
    β B z (flip i d) i l b j s = β B z d i l b j s := by
  simp only [β, ys_flip]

lemma flip_self (d : Fin n → Bool) (i : Fin n) : flip i d i = !d i := by simp [flip]

/-- The square-root arrays of the four-point inequality. -/
def sa (A : Fin r → (Fin n → Bool) → ℝ) (w : Fin r → (Fin n → Bool) → Fin p → ℝ)
    (d : Fin n → Bool) (i : Fin n) (l : Fin r) (a : Bool) : Fin p → ℝ :=
  fun j => sqrt (α A w d i l a j)

def sb (B : Fin r → (Fin n → Bool) → ℝ) (z : Fin r → Fin p → (Fin n → Bool) → Bool)
    (d : Fin n → Bool) (i : Fin n) (l : Fin r) (b : Bool) : Fin p → Bool → ℝ :=
  fun j s => sqrt (β B z d i l b j s)

lemma signed_eq (hA : ∀ l x, 0 ≤ A l x) (hB : ∀ l y, 0 ≤ B l y) (hw : ∀ l x j, 0 ≤ w l x j)
    (d : Fin n → Bool) (i : Fin n) (l : Fin r) (a b : Bool) :
    LPPCP.Frontier.signed (sa A w d i l a) (sb B z d i l b) =
      (∑ v, term A B w z l (Function.update (xs d v) i a) (Function.update (ys d v) i b)) / 2^n := by
  rw [avg_term]
  unfold LPPCP.Frontier.signed sa sb
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  rw [Real.sq_sqrt (α_nn hA hw _ _ _ _ _), Real.sq_sqrt (β_nn hB _ _ _ _ _ _)]

/-- **Lemma 7.3 of the companion paper (local information obstruction).** On the full cube let
`U(x,y) = Σ_l A_l(x) B_l(y) Σ_j w_lj(x) z_lj(y)` with `A_l, B_l ≥ 0`, probability vectors `w_l(x)`,
signs `z_lj(y) = ±1` (here `bit (z l j y)`) and nonnegative inner means. If
`Σ_l A_l(x) B_l(y) ≤ K` for disjoint `x, y`, and at every position `i` and for all disjoint
`x, y` the four-point difference `U₁₀ + U₀₁ - U₀₀ - U₁₁` of the inputs with bits inserted at `i`
is at least `Δ`, then `n Δ / (160 K) ≤ log(1 + 2 r p)`. -/
theorem info_obstruction (hA : ∀ l x, 0 ≤ A l x) (hB : ∀ l y, 0 ≤ B l y)
    (hw : ∀ l x j, 0 ≤ w l x j) (hw1 : ∀ l x, ∑ j, w l x j = 1)
    (hmean : ∀ l x y, 0 ≤ ∑ j, w l x j * LPPCP.bit (z l j y)) (hK : 0 < K)
    (hdisj : ∀ x y, (∀ k, ¬(x k = true ∧ y k = true)) → ∑ l, A l x * B l y ≤ K) {Δ : ℝ}
    (hfour : ∀ (i : Fin n) (x y : Fin n → Bool), (∀ k, ¬(x k = true ∧ y k = true)) →
      Δ ≤ U A B w z (Function.update x i true) (Function.update y i false) +
        U A B w z (Function.update x i false) (Function.update y i true) -
        U A B w z (Function.update x i false) (Function.update y i false) -
        U A B w z (Function.update x i true) (Function.update y i true)) :
    n * Δ / (160 * K) ≤ log (1 + 2 * r * p) := by
  have hpow : (0:ℝ) < 2^n := by positivity
  set κ := fun d => kern A B w z K d with hκdef
  have hnn (d : Fin n → Bool) := kern_nn (z := z) hA hB hw hw1 hK hdisj d
  have hsum (d : Fin n → Bool) := kern_sum (A := A) (B := B) (w := w) (z := z) (K := K) d
  -- the gain of position `i` for owners `d`
  let G : (Fin n → Bool) → Fin n → ℝ := fun d i =>
    (Info.kl (Info.cond (κ d) i false) (Info.law (κ d)) +
      Info.kl (Info.cond (κ d) i true) (Info.law (κ d))) / 2
  have hcard : (Fintype.card (Option (Fin r × Fin p × Bool)) : ℝ) = 1 + 2 * r * p := by
    simp [Fintype.card_option, Fintype.card_prod]; ring
  have hupper (d : Fin n → Bool) : ∑ i, G d i ≤ log (1 + 2 * r * p) := by
    rw [← hcard]; exact Info.info_bits (κ d) (hnn d) (hsum d)
  -- Hellinger lower bound of the gain, restricted to the non-null labels
  have hhell (d : Fin n → Bool) (i : Fin n) :
      (∑ t : Fin r × Fin p × Bool, (sqrt (Info.cond (κ d) i false (some t)) -
        sqrt (Info.cond (κ d) i true (some t)))^2) / 4 ≤ G d i := by
    have hl := Info.hellinger_le (Info.cond (κ d) i false) (Info.cond (κ d) i true)
      (cond_nn (hnn d) i false) (cond_nn (hnn d) i true) (cond_sum (hsum d) i false)
      (cond_sum (hsum d) i true)
    rw [← law_eq (κ d) i] at hl
    refine le_trans ?_ hl
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (sq_nonneg _)
  -- the two halves of the Hellinger sum
  set X : (Fin n → Bool) → Fin n → ℝ := fun d i => ∑ l, LPPCP.Frontier.hell
    (sa A w d i l false) (sa A w d i l true) (sb B z d i l false) (sb B z d i l false) with hX
  set Y : (Fin n → Bool) → Fin n → ℝ := fun d i => ∑ l, LPPCP.Frontier.hell
    (sa A w d i l false) (sa A w d i l false) (sb B z d i l false) (sb B z d i l true) with hY
  have hsqrt (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : sqrt (u * v / K) = sqrt u * sqrt v / sqrt K := by
    rw [Real.sqrt_div (mul_nonneg hu hv), Real.sqrt_mul hu]
  have hK' : 0 < sqrt K := Real.sqrt_pos.mpr hK
  have hleft (d : Fin n → Bool) (i : Fin n) (hd : d i = true) : X d i / (4 * K) ≤ G d i := by
    refine le_trans (le_of_eq ?_) (hhell d i)
    simp only [hκdef, cond_left hd, Fintype.sum_prod_type]
    rw [hX]; simp only [LPPCP.Frontier.hell, sa, sb, sum_div]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
    rw [hsqrt _ _ (α_nn hA hw _ _ _ _ _) (β_nn hB _ _ _ _ _ _),
      hsqrt _ _ (α_nn hA hw _ _ _ _ _) (β_nn hB _ _ _ _ _ _)]
    field_simp
    rw [Real.sq_sqrt hK.le]
  have hright (d : Fin n → Bool) (i : Fin n) (hd : d i = false) : Y d i / (4 * K) ≤ G d i := by
    refine le_trans (le_of_eq ?_) (hhell d i)
    simp only [hκdef, cond_right hd, Fintype.sum_prod_type]
    rw [hY]; simp only [LPPCP.Frontier.hell, sa, sb, sum_div]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
    rw [hsqrt _ _ (α_nn hA hw _ _ _ _ _) (β_nn hB _ _ _ _ _ _),
      hsqrt _ _ (α_nn hA hw _ _ _ _ _) (β_nn hB _ _ _ _ _ _)]
    field_simp
    rw [Real.sq_sqrt hK.le]
  -- the four-point inequality, averaged over the data
  have hfour' (d : Fin n → Bool) (i : Fin n) : Δ ≤ 20 * (X d i + Y d i) := by
    have hdata : Δ ≤ ∑ l, (LPPCP.Frontier.signed (sa A w d i l true) (sb B z d i l false) +
        LPPCP.Frontier.signed (sa A w d i l false) (sb B z d i l true) -
        LPPCP.Frontier.signed (sa A w d i l false) (sb B z d i l false) -
        LPPCP.Frontier.signed (sa A w d i l true) (sb B z d i l true)) := by
      let f : Fin r → (Fin n → Bool) → ℝ := fun l v =>
        term A B w z l (Function.update (xs d v) i true) (Function.update (ys d v) i false) +
        term A B w z l (Function.update (xs d v) i false) (Function.update (ys d v) i true) -
        term A B w z l (Function.update (xs d v) i false) (Function.update (ys d v) i false) -
        term A B w z l (Function.update (xs d v) i true) (Function.update (ys d v) i true)
      have hl (l : Fin r) : LPPCP.Frontier.signed (sa A w d i l true) (sb B z d i l false) +
          LPPCP.Frontier.signed (sa A w d i l false) (sb B z d i l true) -
          LPPCP.Frontier.signed (sa A w d i l false) (sb B z d i l false) -
          LPPCP.Frontier.signed (sa A w d i l true) (sb B z d i l true) =
          (∑ v, f l v) / 2^n := by
        simp only [signed_eq hA hB hw, f, sum_add_distrib, sum_sub_distrib]; ring
      have hU (v : Fin n → Bool) : ∑ l, f l v =
          U A B w z (Function.update (xs d v) i true) (Function.update (ys d v) i false) +
          U A B w z (Function.update (xs d v) i false) (Function.update (ys d v) i true) -
          U A B w z (Function.update (xs d v) i false) (Function.update (ys d v) i false) -
          U A B w z (Function.update (xs d v) i true) (Function.update (ys d v) i true) := by
        simp only [f, U, sum_add_distrib, sum_sub_distrib]
      simp only [hl]
      rw [← sum_div, sum_comm, le_div_iff₀ hpow]
      have := sum_le_sum fun v (_ : v ∈ univ) => hfour i (xs d v) (ys d v) (disjoint_xs_ys d v)
      simp only [sum_const, card_univ, nsmul_eq_mul, card_cube, ← hU] at this
      linarith
    refine hdata.trans ?_
    rw [hX, hY, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have hbsum (c : Bool) (j : Fin p) : ∑ s, (sb B z d i l c j s)^2 =
        (∑ v, B l (Function.update (ys d v) i c)) / 2^n := by
      simp only [sb]
      rw [Finset.sum_congr rfl fun s _ => Real.sq_sqrt (β_nn hB d i l c j s)]
      simp only [β, ← sum_div]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_bool]
      cases z l j (Function.update (ys d v) i c) <;> simp
    have hb := hbsum false
    have hd' := hbsum true
    have h0 : 0 ≤ LPPCP.Frontier.signed (sa A w d i l false) (sb B z d i l false) := by
      rw [signed_eq hA hB hw]
      exact div_nonneg (sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hA _ _) (hB _ _))
        (hmean _ _ _)) hpow.le
    have h1 : 0 ≤ LPPCP.Frontier.signed (sa A w d i l true) (sb B z d i l true) := by
      rw [signed_eq hA hB hw]
      exact div_nonneg (sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hA _ _) (hB _ _))
        (hmean _ _ _)) hpow.le
    exact LPPCP.Frontier.four_point _ _ _ _ hb hd' h0 h1
  -- pair the owners of each position
  have hpair (d : Fin n → Bool) (i : Fin n) : Δ / (80 * K) ≤ G d i + G (flip i d) i := by
    have hsa : ∀ l a, sa A w (flip i d) i l a = sa A w d i l a := fun l a => by
      funext j; simp only [sa, α_flip]
    have hsb : ∀ l b, sb B z (flip i d) i l b = sb B z d i l b := fun l b => by
      funext j s; simp only [sb, β_flip]
    have hXf : X (flip i d) i = X d i := by simp only [hX, hsa, hsb]
    have hYf : Y (flip i d) i = Y d i := by simp only [hY, hsa, hsb]
    have hbound : Δ / (80 * K) ≤ X d i / (4 * K) + Y d i / (4 * K) := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hfour' d i]
    cases hdi : d i
    · have h1 := hright d i hdi
      have h2 := hleft (flip i d) i (by rw [flip_self, hdi]; rfl)
      rw [hXf] at h2; linarith
    · have h1 := hleft d i hdi
      have h2 := hright (flip i d) i (by rw [flip_self, hdi]; rfl)
      rw [hYf] at h2; linarith
  have hsum_i (i : Fin n) : 2^n * Δ / (160 * K) ≤ ∑ d, G d i := by
    have hflip : ∑ d, G (flip i d) i = ∑ d, G d i :=
      Equiv.sum_comp (flip_involutive i).toPerm (fun d => G d i)
    have := sum_le_sum fun d (_ : d ∈ univ) => hpair d i
    rw [sum_add_distrib, hflip, sum_const, card_univ, nsmul_eq_mul, card_cube] at this
    have h2 : 2^n * Δ / (160 * K) = (2^n * (Δ / (80 * K))) / 2 := by ring
    rw [h2]; linarith
  have htotal := sum_le_sum fun i (_ : i ∈ univ) => hsum_i i
  rw [sum_comm] at htotal
  have hup := sum_le_sum fun d (_ : d ∈ univ) => hupper d
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, card_cube] at htotal hup
  have : (n:ℝ) * (2^n * Δ / (160 * K)) ≤ 2^n * log (1 + 2 * r * p) := htotal.trans hup
  have h3 : (n:ℝ) * (2^n * Δ / (160 * K)) = 2^n * (n * Δ / (160 * K)) := by ring
  rw [h3] at this
  exact le_of_mul_le_mul_left this hpow

end Main

end Paper.Obstruction

end Lemmata.BoundedIndependence
