module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Rate
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A concrete family over fields of size `4k`, `k=2^n`. Every enumeration of
the field works, so no search for a good permutation is part of the algorithm.
The declared matroid is uniquely determined by the verified independence rule. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
open scoped Topology
namespace LPPCP.Bases.RS

abbrev H (n : ℕ) := n+2
abbrev K (n : ℕ) := 2^n
abbrev M (n : ℕ) := length (H n) (K n)
abbrev D (n : ℕ) := 12 * H n * K n
abbrev GF (n : ℕ) := GaloisField 2 (H n)

instance gfFinite (n : ℕ) : Fintype (GF n) := Fintype.ofFinite _

lemma cardinal (n : ℕ) : Fintype.card (GF n) = 2^H n := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (H n) (by unfold H; omega)

lemma order (n : ℕ) : 2^H n = 4*K n := by unfold H K; rw [pow_add]; ring

lemma size (n : ℕ) : M n = 16*D n := by unfold M D length; ring

lemma size_pos (n : ℕ) : 0 < M n := by unfold M length H K; positivity

lemma frac (n : ℕ) : (D n:ℝ) / M n = 1/16 := by
  have hn := size_pos n
  rw [div_eq_iff (by positivity),size n]; push_cast; ring

def index (n : ℕ) : GF n ≃ Fin (2^H n) := Fintype.equivFinOfCardEq (cardinal n)

def nodes (n : ℕ) : Fin (3*K n) ↪ GF n :=
  (Fin.castLEEmb (show 3*K n ≤ 2^H n by rw [order]; omega)).trans (index n).symm.toEmbedding

def alphabet (n : ℕ) := inner (index n)

abbrev Concrete (n d : ℕ) := Model (nodes n) (alphabet n) d

def instanceAt (n d : ℕ) (hd : d ≤ D n) : Concrete n d :=
  Classical.choice (model (nodes n) (inner_dist (index n)) hd)

def family (n : ℕ) := instanceAt n (D n) le_rfl

def price (n : ℕ) := centers (row (nodes n) (alphabet n))

/-- Oracle for the whole family, including smaller choices of the radius. -/
theorem test (n d : ℕ) (hd : d ≤ D n) (I : Finset (Ground (M n))) :
    (instanceAt n d hd).M.Indep (I : Set (Ground (M n))) ↔ I.card ≤ M n ∧
      ∀ b : Bool, (I ∩ price n (oracle (nodes n) (alphabet n) (guess I b))).card ≤ M n - d :=
  independence (instanceAt n d hd) (inner_dist (index n)) hd I

lemma growth : Tendsto K atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)

lemma ground_growth : Tendsto M atTop atTop := by
  apply tendsto_atTop_mono _ growth
  intro n; unfold M length; exact (show K n ≤ 3*K n by omega).trans
    (Nat.le_mul_of_pos_right _ (by unfold H; positivity))

/-- A quadratic in `h` is negligible compared with any positive power of `k`. -/
lemma small {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (H n:ℝ)^2 * (K n:ℝ)^(-a)) atTop (𝓝 0) := by
  let r := (2:ℝ)^(-a)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (show 0 ≤ r by unfold r; positivity) hr).comp
    (tendsto_add_atTop_nat 2)
  have ht := h.div_const (r^2)
  rw [zero_div] at ht
  apply ht.congr'; filter_upwards with n
  change (↑(n+2 : ℕ) : ℝ)^2 * r^(n+2) / r^2 = _
  have hp : 0 < r := by unfold r; positivity
  rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  unfold H K r; push_cast; rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]

lemma cutoff : Tendsto (fun n => threshold (H n) (K n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by unfold threshold K; positivity) _ (small (by norm_num : (0:ℝ) < 3/44))
  intro n; unfold threshold; gcongr; exact le_self_pow₀ (by unfold H; norm_cast; omega) (by decide)

/-- All radii and all normalized certificates simultaneously. -/
theorem all_radii : ∀ᶠ n : ℕ in atTop, ∀ d (hd : d ≤ D n) (η : ℝ),
    threshold (H n) (K n) ≤ η → η ≤ 1 →
    Requires (gap (instanceAt n d hd).M (price n) (M n) η) (exp (rate (H n) (K n) η / 8192)) := by
  filter_upwards [growth.eventually bound] with n hn
  intro d hd η he he'
  exact hn (instanceAt n d hd) (inner_dist (index n)) hd (by unfold H; omega) (cardinal n)
    ((cardinal n).trans (order n)).le η he he'

/-- A fixed explicit family before *all* positive fixed thresholds. No
coding, construction, or decoding parameters remain as hypotheses. -/
theorem explicit_family (η : ℝ) (he : 0 < η) (he' : η ≤ 1/16) :
    ∀ᶠ n : ℕ in atTop, Requires (gap (family n).M (price n) (M n) η)
      (exp (rate (H n) (K n) η / 8192)) := by
  filter_upwards [all_radii,cutoff.eventually (gt_mem_nhds he)] with n hn hu
  exact hn _ le_rfl _ (le_of_lt hu) (by linarith)

end LPPCP.Bases.RS
