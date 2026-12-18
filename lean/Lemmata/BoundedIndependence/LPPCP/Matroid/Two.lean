module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.AlphabetRank

/-! One explicit sequence of elementary split matroids hard for every fixed
maximization factor < 2. There are at most `12 K²` elements, where `K=2^n`.
The upper threshold is sharp for this sequence by the cardinality relaxation. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
open scoped Classical
namespace LPPCP.Bases.RS.Large

def dim (n : ℕ) := K n / H n + 1
def rank (n : ℕ) := dim n + 2*K n

lemma k_pos (n : ℕ) : 0 < K n := by unfold K; positivity
lemma h_pos (n : ℕ) : 0 < H n := by unfold H; omega
lemma rank_pos (n : ℕ) : 0 < rank n := by unfold rank dim; positivity

lemma dim_le (n : ℕ) : dim n ≤ K n :=
  Nat.div_lt_self (k_pos n) (by unfold H; omega)

lemma dim_mul (n : ℕ) : K n ≤ dim n * H n := by
  have h := Nat.mod_add_div (K n) (H n)
  have he := Nat.mod_lt (K n) (h_pos n)
  unfold dim; rw [Nat.add_mul,one_mul,mul_comm (K n / H n)]; omega

lemma rank_le (n : ℕ) : rank n ≤ 3*K n := by unfold rank; have := dim_le n; omega

lemma ground (n : ℕ) : Fintype.card (Point (GF n) (rank n)) ≤ 12*(K n)^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,cardinal,order]
  exact (Nat.mul_le_mul_right _ (rank_le n)).trans_eq (by ring)

def locations (n : ℕ) : Fin (rank n) ↪ GF n := (Fin.castLEEmb (rank_le n)).trans (nodes n)

abbrev shape (n : ℕ) : rank n = dim n + 2*K n := rfl

def family (n : ℕ) := mat (locations n) (shape n)

theorem test (n : ℕ) (I : Finset (Point (GF n) (rank n))) :
    (family n).Indep (I : Set (Point (GF n) (rank n))) ↔ I.card ≤ rank n ∧
      (I ∩ center (locations n) (candidate (locations n) (dim n) (K n) I)).card ≤ rank n - K n :=
  independence (locations n) (shape n) I

/-- Even the relaxation keeping just the cardinality bound and nonnegativity
has value at most twice the true optimum for the indicated objectives. -/
theorem twice (n : ℕ) (x : Msg (GF n) (dim n)) :
    ∃ B : Base (family n), rank n ≤ 2*payoff (locations n) (shape n) x (forget _ (shape n) B) := by
  obtain ⟨B,hB⟩ := (optimum (locations n) (shape n) x).2
  exact ⟨B,by rw [hB]; unfold rank; omega⟩

variable {α γ : ℝ}

lemma sparse (hg : 0 < γ) : ∀ᶠ n : ℕ in atTop, (dim n:ℝ) ≤ 2*γ*K n := by
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).comp growth
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  filter_upwards [hk.eventually (eventually_ge_atTop (1/γ)),hh.eventually (eventually_ge_atTop (1/γ))]
    with n hk hh
  have hk' : (1:ℝ) ≤ K n * γ := (div_le_iff₀ hg).mp hk
  have hh' : (1:ℝ) ≤ H n * γ := (div_le_iff₀ hg).mp hh
  have he : ((K n / H n:ℕ):ℝ) * H n ≤ K n := by exact_mod_cast Nat.div_mul_le_self (K n) (H n)
  rw [dim,Nat.cast_add,Nat.cast_one]
  linarith only [hk',mul_le_mul_of_nonneg_right he hg.le,
    mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) (K n / H n))]

def shift (n : ℕ) (α : ℝ) := ((rank n:ℝ) - α*((rank n:ℝ)-K n))/rank n

lemma margin (ha : 1 ≤ α) (ha' : α < 2) :
    ∀ᶠ n : ℕ in atTop, (2-α)/4 ≤ shift n α ∧ shift n α ≤ 1 := by
  filter_upwards [sparse (by linarith : 0 < (2-α)/4)] with n hn
  have hm : 0 < (rank n:ℝ) := by exact_mod_cast rank_pos n
  have hp : (rank n:ℝ) = dim n + 2*(K n:ℝ) := by rw [rank]; push_cast; rfl
  rw [shift,le_div_iff₀ hm,div_le_one hm,hp]
  constructor
  · linarith only [hn,mul_le_mul_of_nonneg_right ha'.le (Nat.cast_nonneg (α := ℝ) (dim n))]
  · have hk : (0:ℝ) ≤ K n := by positivity
    have hd : (0:ℝ) ≤ dim n := by positivity
    exact sub_le_self _ (mul_nonneg (by linarith) (by linarith))

lemma budget (hg : 0 < γ) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, γ ≤ η →
    ((K n:ℝ)^(1/7:ℝ))^6 ≤ dim n*(η/H n)^9 := by
  filter_upwards [largeK (by norm_num : (0:ℝ) < 1/7) (show 0 < γ^9 by positivity)] with n hn
  intro η he
  have hk : 0 < (K n:ℝ) := by exact_mod_cast k_pos n
  have hh : 0 < (H n:ℝ) := by exact_mod_cast h_pos n
  have hd : (K n:ℝ) ≤ dim n * (H n:ℝ) := by exact_mod_cast dim_mul n
  have ht : (H n:ℝ)^10 ≤ η^9 * (K n:ℝ)^(1/7:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le he 9) (by positivity))
    linarith only [hn,show (0:ℝ) ≤ (H n:ℝ)^10 by positivity]
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hh
  have hu := mul_le_mul_of_nonneg_right ht (pow_nonneg (rpow_nonneg hk.le (1/7)) 6)
  have hx : (K n:ℝ)^(1/7:ℝ) * ((K n:ℝ)^(1/7:ℝ))^6 = K n := by
    rw [← pow_succ',← rpow_mul_natCast hk.le,show (1/7:ℝ)*(↑(7:ℕ):ℝ) = 1 by norm_num,rpow_one]
  rw [mul_assoc (η^9),hx] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hd (pow_nonneg (hg.le.trans he) 9)]

def amount (n : ℕ) := exp ((K n:ℝ)^(1/7:ℝ)/8192)

/-- No coding, verifier, or complexity assumptions. One common sequence works
for all fixed factors below two, both on bases and on independent sets. -/
theorem below_two (ha : 1 ≤ α) (ha' : α < 2) : ∀ᶠ n : ℕ in atTop,
    Requires (onBases (locations n) (shape n) α) (amount n) ∧
    Requires (certificate (locations n) (shape n) α) (amount n) := by
  let γ := (2-α)/4
  have hg : 0 < γ := by unfold γ; linarith
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/7)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp growth)
  filter_upwards [margin ha ha',budget hg,cutoff.eventually (gt_mem_nhds hg),
    ht.eventually (eventually_ge_atTop 512),growth.eventually (exponential_absorbs
      (by norm_num : (0:ℝ) < 1/7) (by norm_num : (0:ℝ) < 1/8192) (by norm_num : (0:ℝ) < 112))]
      with n hη hb hl hs hE
  let η := shift n α
  have hm : (rank n:ℝ)*η = rank n - α*((rank n:ℝ)-K n) :=
    mul_div_cancel₀ _ (by have := rank_pos n; positivity)
  have h₀ : γ ≤ η := hη.1
  have hr := finite (locations n) (shape n) (cardinal n) (h_pos n) (rank_pos n) hm (hg.trans_le h₀)
    hη.2 (s := (K n:ℝ)^(1/7:ℝ)) hs (hb η h₀)
  have hz := (rate_lower (h_pos n) (k_pos n) ((le_of_lt hl).trans h₀)).2
  have hq : ((rank n * Fintype.card (GF n):ℕ):ℝ) ≤ 12*(K n:ℝ)^2 := by
    have he := ground n; rw [Fintype.card_prod,Fintype.card_fin] at he; exact_mod_cast he
  have hu : 112*(K n:ℝ)^3 ≤ amount n := by
    apply le_trans (le_trans (le_add_of_nonneg_left (exp_pos _).le) hE)
    unfold amount; apply exp_monotone; linarith
  have hw : amount n ≤ η/H n/8 * exp ((K n:ℝ)^(1/7:ℝ)/4096) -
      (rank n * Fintype.card (GF n):ℕ) - 1 := by
    apply le_trans (absorb (by exact_mod_cast k_pos n) hu hz)
    linarith only [hq]
  exact ⟨fun I V _ _ _ P => hw.trans (hr.1 I V P),fun I V _ _ _ P => hw.trans (hr.2 I V P)⟩

/-- The bound in terms of ground-set cardinality rather than the field parameter. -/
theorem in_elements (n : ℕ) :
    exp ((Fintype.card (Point (GF n) (rank n)):ℝ)^(1/14:ℝ)/16384) ≤ amount n := by
  have hg : (Fintype.card (Point (GF n) (rank n)):ℝ) ≤ 12*(K n:ℝ)^2 := by exact_mod_cast ground n
  have ht : (Fintype.card (Point (GF n) (rank n)):ℝ)^(1/14:ℝ) ≤ 2*(K n:ℝ)^(1/7:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 14 ≠ 0) (by positivity)
    rw [mul_pow,← rpow_mul_natCast (by positivity),← rpow_mul_natCast (by positivity),
      show (1/14:ℝ)*(↑(14:ℕ):ℝ) = 1 by norm_num,rpow_one,
      show (1/7:ℝ)*(↑(14:ℕ):ℝ) = 2 by norm_num,rpow_two]
    linarith only [hg,sq_nonneg (K n:ℝ)]
  unfold amount; apply exp_monotone; linarith only [ht]

/-- At factor two the common LP for the displayed objectives needs only
one nonnegativity inequality per element and the cardinality bound. -/
theorem at_two (n : ℕ) :
    Nonempty (Formulation (certificate (locations n) (shape n) 2)
      (Option (Point (GF n) (rank n))) (ℝ × (Point (GF n) (rank n) → ℝ))) := by
  let E := Point (GF n) (rank n)
  let V := ℝ × (E → ℝ)
  let t : V →ₗ[ℝ] ℝ := LinearMap.fst ..
  let coord : E → V →ₗ[ℝ] ℝ := fun e => (LinearMap.proj e).comp (LinearMap.snd ..)
  let total : V →ₗ[ℝ] ℝ := (rank n:ℝ) • t - ∑ e, coord e
  let u := locations n
  let p := shape n
  let y (I : Free u p) : V := (1,fun e => if e ∈ I.val then 1 else 0)
  have eval (I : Free u p) (e : E) : coord e (y I) = if e ∈ I.val then 1 else 0 := rfl
  have unit (I : Free u p) : t (y I) = 1 := rfl
  refine ⟨{ height := t, ineq := fun i => Option.elim i total coord,
            obj := fun x => (2*((rank n:ℝ)-K n)) • t - ∑ e ∈ center u x, coord e,
            point := y, normalized := unit, feasible := ?_, realize := ?_, valid := ?_ }⟩
  · rintro (_|e) I
    · have h := (((packing u p).indep_iff).mp I.property).1
      change 0 ≤ total (y I)
      simp [total,LinearMap.sum_apply,unit,eval]; exact_mod_cast h
    · change 0 ≤ coord e (y I); rw [eval]; split <;> norm_num
  · intro x I
    have he : (center u x).filter (· ∈ I.val) = I.val ∩ center u x := by ext; simp [and_comm]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,unit,smul_eq_mul,mul_one,LinearMap.sum_apply,
      eval,Finset.sum_boole,he]; rfl
  · intro x z hz hi
    have ht : 0 ≤ total z := hi none
    simp only [total,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hz,mul_one,
      LinearMap.sum_apply,sub_nonneg] at ht ⊢
    have he : (rank n:ℝ) ≤ 2*((rank n:ℝ)-K n) := by
      rw [rank]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (dim n)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hi (some e))).trans
      (ht.trans he)

end LPPCP.Bases.RS.Large
