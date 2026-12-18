module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Transfer
public import Mathlib.LinearAlgebra.Lagrange

/-! Reed--Solomon words and their monic translate. Unbiased bit projections
are needed only for a bijective serialization, not for the redundant inner code. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Polynomial
namespace LPPCP.Bases.RS
variable {F : Type} {n h k : ℕ}

def block (w : Cube (n*h)) (i : Fin n) : Cube h := fun j => w (finProdFinEquiv (i,j))

def join (u : F → Cube h) (x : Fin n → F) : Cube (n*h) := fun j =>
  u (x (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

@[simp] lemma block_join (u : F → Cube h) (x : Fin n → F) (i : Fin n) :
    block (join u x) i = u (x i) := by funext j; simp [block,join]

def serialize (u : F ≃ Cube h) : (Fin n → F) ≃ Cube (n*h) where
  toFun := join u
  invFun w i := u.symm (block w i)
  left_inv x := by ext i; simp
  right_inv w := by
    funext j; obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp [block,join]

lemma blocks (w z : Cube (n*h)) : dist w z = ∑ i : Fin n, dist (block w i) (block z i) := by
  rw [dist,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]; rfl

lemma join_dist (u : F → Cube h) (x y : Fin n → F) :
    dist (join u x) (join u y) = ∑ i, dist (u (x i)) (u (y i)) := by simp [blocks]

def errors [DecidableEq F] (x y : Fin n → F) := univ.filter fun i => x i ≠ y i

lemma agreements [DecidableEq F] (x y : Fin n → F) :
    (errors x y).card + (univ.filter fun i => x i = y i).card = n := by
  simpa [errors] using card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ y i)

lemma block_charge [DecidableEq F] {w z : Cube (n*h)} {x y : Fin n → F} {a : ℝ}
    (ha : ∀ i, x i ≠ y i → a ≤ dist (block w i) (block z i)) :
    a * (errors x y).card ≤ dist w z := by
  rw [blocks,mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (s := errors x y) fun i hi => ha i (mem_filter.mp hi).2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => val_nn _)

variable [Field F]

abbrev Msg (F : Type) [Field F] (k : ℕ) := ↥(degreeLT F k)

instance msgFinite [Fintype F] : Fintype (Msg F k) :=
  Fintype.ofEquiv _ (degreeLTEquiv F k).symm.toEquiv

def word (v : Fin n ↪ F) (p : F[X]) (i : Fin n) := p.eval (v i)

def code (v : Fin n ↪ F) (x : Msg F k) := word v x.val

def monicWord (v : Fin n ↪ F) (x : Msg F k) := word v (X^k + x.val)

lemma msg_deg (x : Msg F k) : x.val.degree < k := mem_degreeLT.mp x.property

lemma top_deg (x : Msg F k) : (X^k + x.val).degree = (k : WithBot ℕ) := by
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact msg_deg x),degree_X_pow]

lemma coincident [DecidableEq F] (v : Fin n ↪ F) {p q : F[X]}
    (hp : p.degree < k) (hq : q.degree < k) (he : (errors (word v p) (word v q)).card + k ≤ n) :
    p = q := by
  let s := univ.filter fun i => word v p i = word v q i
  have h := agreements (word v p) (word v q)
  have hs : k ≤ s.card := by unfold s; omega
  exact eq_of_degrees_lt_of_eval_index_eq s v.injective.injOn
    (hp.trans_le (by exact_mod_cast hs)) (hq.trans_le (by exact_mod_cast hs))
    (fun _ hi => (mem_filter.mp hi).2)

lemma apart [DecidableEq F] (v : Fin (3*k) ↪ F) {x y : Msg F k} (h : x ≠ y) :
    2*k ≤ (errors (code v x) (code v y)).card := by
  by_contra! h'
  exact h (Subtype.ext (coincident v (msg_deg x) (msg_deg y) (by unfold code at h'; omega)))

lemma coset [DecidableEq F] (v : Fin (3*k) ↪ F) (x y : Msg F k) :
    2*k ≤ (errors (code v x) (monicWord v y)).card := by
  by_contra! h'
  have hp : (X^k + y.val).degree < (↑(k+1) : WithBot ℕ) := by rw [top_deg]; exact_mod_cast Nat.lt_succ_self k
  have he := coincident v ((msg_deg x).trans (show (k : WithBot ℕ) < ↑(k+1 : ℕ) by exact_mod_cast Nat.lt_succ_self k))
    hp (by unfold code monicWord at h'; omega)
  have hh := msg_deg x; rw [he,top_deg] at hh; exact lt_irrefl _ hh

/-- Translation by a degree-`< k` interpolant changes any prescribed `k`
symbols arbitrarily. Averaging over the perturbation kills every short parity. -/
theorem uniform [Fintype F] (v : Fin n ↪ F) (u : F ≃ Cube h) (q : F[X]) :
    UniformTo (Law.uniform (Msg F k)) (fun x => join u (word v (q + x.val))) k := by
  classical
  intro S hs hn
  let t := S.image (fun i => (finProdFinEquiv.symm i).1)
  have ht : t.card ≤ k := card_image_le.trans hs
  let P (z : Fin n → F) : Msg F k := ⟨Lagrange.interpolate t v z,
    mem_degreeLT.mpr ((Lagrange.degree_interpolate_lt z v.injective.injOn).trans_le (by exact_mod_cast ht))⟩
  let f (x : Msg F k) := chi S (join u (word v (q + x.val)))
  let μ := Law.uniform (Msg F k)
  let ν := Law.uniform (Fin n → F)
  have hx (z : Fin n → F) : μ.avg (fun x => f (x + P z)) = μ.avg f := by
    exact Fintype.sum_equiv (Equiv.addRight (P z)) _ _ (fun _ => rfl)
  have hz (x : Msg F k) : ν.avg (fun z => f (x + P z)) = 0 := by
    let e := (Equiv.addLeft (word v (q + x.val))).trans (serialize u)
    apply Eq.trans _ (U_chi S hn)
    unfold Law.avg U ν Law.uniform
    apply Fintype.sum_equiv e; intro z
    change (Fintype.card (Fin n → F) : ℝ)⁻¹ * f (x + P z) =
      (Fintype.card (Cube (n*h)) : ℝ)⁻¹ * chi S (e z)
    rw [Fintype.card_congr e]; congr 1
    apply prod_congr rfl; intro i hi
    have hi' : (finProdFinEquiv.symm i).1 ∈ t := mem_image_of_mem _ hi
    have he := Lagrange.eval_interpolate_at_node z v.injective.injOn hi'
    change bit (u ((q + (x.val + (P z).val)).eval _) _) = bit (u ((q + x.val).eval _ + z _) _)
    rw [← add_assoc,Polynomial.eval_add]; simp only [P,he]
  have ha : ν.avg (fun z => μ.avg (fun x => f (x + P z))) = μ.avg (fun x => ν.avg (fun z => f (x + P z))) := by
    simp only [Law.avg,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  simpa only [hx,hz,Law.const] using ha

end LPPCP.Bases.RS
