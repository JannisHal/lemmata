module

public import Lemmata.PerfectComm.Paper.Det.Error

@[expose] public section

/-! The deterministic merge uses the same floor, mixed-vertex reserve
and clipping operation as the sampling merge. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical
open StabGen (Labels amount unit unit_mass unit_nn unit_prob unit_damp amount_damp)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect)
variable {α : Type} {G : SimpleGraph α} {l s : Logbook α} {U Y V : Finset α}
  {m a t b J L e e' t' c r : ℕ} {w : α → ℝ} {go : Routine α}

lemma old_discount (h : Merge.Ready G w V m a t e Y l) :
    amount (unit w V) (1/2^(2*a)) Y (need l) ≤ 5/4*(2:ℝ)^a*(1/2^(2*t)) := by
  have pw := h.pos
  have old : Weighted.mass (damp (unit w V) a l) Y ≤ 5/4*(1/2^(2*t)) := by
    rw [unit_damp w h.subset]
    exact (div_le_div_of_nonneg_right h.total pw.le).trans_eq (by
      unfold Merge.twiceLimit; field_simp)
  apply le_trans _ ((mul_le_mul_of_nonneg_left old (by positivity : 0 ≤ (2:ℝ)^a)).trans_eq (by ring))
  unfold amount Weighted.mass
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have small : freq l x ≤ 2*need l x+1 := by rw [need_eq h.unmixed hx]; omega
  have scale : a*freq l x ≤ a+2*a*need l x := (Nat.mul_le_mul_left a small).trans_eq (by ring)
  simp only [damp,one_div_pow,← pow_mul,mul_one_div]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((2:ℝ)^a),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) scale) (unit_nn h.nn V x)

lemma old_log (h : Merge.Ready G w V m a t e Y l) :
    Logged G (unit w V) (5/2^e) l := by
  intro f T hm x hx
  have pw := h.pos
  rw [deg,unit_mass w ((nbr_sub ..).trans ((h.inside f T hm).trans h.subset))]
  exact (div_le_div_of_nonneg_right (h.log f T hm x hx) pw.le).trans_eq (by
    unfold Merge.eta; field_simp)

lemma pay (h : Merge.Ready G w V m a t (sparsity t b) Y l)
    (mb : m ≤ 2^b) (at' : 7*a ≤ t) (kt : k t b ≤ 2^t) (time : t'+a+1 ≤ 2*t)
    (sub : U ⊆ Y)
    (out : Result (scheme m a t b J e') G Y l (unit w V) U s) :
    Merge.Refined G w V m a (sparsity t b) t' e' U s := by
  have pw := h.pos
  refine ⟨out.len,StabGen.ununit_log pw out.log
    (fun f T ht => (out.inside f T ht).trans h.subset),?_⟩
  let p := scheme m a t b J e'
  have cost : amount (unit w V) (1/2^(2*a)) U (freq s) ≤
      17/16*amount (unit w V) (1/2^(2*a)) Y (need l) + error p := out.charge
  rw [amount_damp,unit_damp w (sub.trans h.subset)] at cost
  have err := errors mb at' kt J e'
  have nn : 0 ≤ 1/(2:ℝ)^(2*t) := by positivity
  have low := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=a)) nn
  have bound : Weighted.mass (damp w (2*a) s) U / Weighted.mass w V + 8*(m:ℝ)^2*p.p ≤
      2*(2:ℝ)^a*(1/2^(2*t)) := by
    change error p + 8*(m:ℝ)^2*p.p ≤ _ at err
    linarith only [cost,err,low,nn,old_discount h]
  apply le_trans _ (Merge.shift pw.le time)
  apply (div_le_div_iff_of_pos_right pw).mp
  convert bound using 1
  · simp only [p,scheme,Merge.eta]
    field_simp
  · field_simp

def price (m a t b e' : ℕ) := 2*m*(4*m*ell a t b + H e' (k t b))

variable [Fintype α] [StabGen.Labels α] [Nonempty α]

def byAnchors (G : SimpleGraph α) (m a t b J e' : ℕ) : Merge.Refiner α :=
  fun V w Y l => run (scheme m a t b J e') G Y (unit w V) l

theorem reduces (pg : Perfect G) (pm : 1 ≤ m) (pe : 1 ≤ e') (mb : m ≤ 2^b)
    (nl : Fintype.card α < 2^L) (lj : L < 2^J) (jt : J ≤ 2*t)
    (at' : 7*a ≤ t) (kt : k t b ≤ 2^t) (time : t'+a+1 ≤ 2*t) :
    Merge.Reduces G m a t (sparsity t b) t' e' (price m a t b e')
      (byAnchors G m a t b J e') := by
  intro V w Y l h
  have v := valid pm pe mb nl lj jt a
  apply (run_ok v pg (unit_prob h.nn h.pos) (old_log h) h.len Y).mono le_rfl
  exact fun _ sub _ out => pay h mb at' kt time sub out

/-- Lemma detmerge. The new step implements the same stage, with the
per-color cost of four m anchor names plus a rooted sparsify message. -/
theorem detmerge (pg : Perfect G) (pm : 1 ≤ m) (pe : 1 ≤ e') (mb : m ≤ 2^b)
    (nl : Fintype.card α < 2^L) (lj : L < 2^J) (jt : J ≤ 2*t)
    (at' : 7*a ≤ t) (kt : k t b ≤ 2^t) (time : t'+a+1 ≤ 2*t)
    (old : Stage G m a t (sparsity t b) r c go) :
    Stage G m (2*a) t' e' (2*r+4*m^2)
      (2*c+2*m*(4*m*ell a t b+H e' (k t b)))
      (Merge.combine a t go (byAnchors G m a t b J e')) :=
  Merge.combine_ok old (reduces pg pm pe mb nl lj jt at' kt time)

end Lemmata.PerfectComm.Paper.Det
