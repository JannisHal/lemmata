module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Circuit
public import Lemmata.BoundedIndependence.LPPCP.Distant

/-! Simultaneous per-coordinate verification of arbitrary Boolean feature vectors.
The codeword and the honest proofs are shared by all objective distributions.
The existential circuits describe the padded readout languages, not a row. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Frontier
variable {p M w K : ℕ} {W : Cube p → Prop} {D : Cube p → Cube M} {τ : ℝ}

def padded (z : Cube M) (b : Bool) : Cube (M+M) := Fin.append z (fun _ : Fin M => b)

lemma padded_dist (x y : Cube M) (b c : Bool) :
    dist (padded x b) (padded y c) = dist x y + M * val (b ^^ c) := by
  unfold dist padded; rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The extra word queries in the second half are all routed to one bit per feature. -/
structure Lists (M p : ℕ) where
  P : Fin p → ℕ
  R : Fin p → ℕ
  T : (j : Fin p) → Fin (R j) → LocalTest (M+M) (P j) 7
  pos : ∀ j, 0 < R j

namespace Lists
variable (L : Lists M p)

abbrev Proofs := (j : Fin p) → Cube (L.P j)

def err (z : Cube M) (u : Cube p) (π : L.Proofs) (j : Fin p) : ℝ :=
  localRejection (L.T j) (padded z (u j)) (π j)

def Joint (W : Cube p → Prop) (D : Cube p → Cube M) (τ : ℝ) : Prop :=
  (∀ v, W v → ∃ π : L.Proofs, ∀ j, L.err (D v) v π j = 0) ∧
  (∀ z u (π : L.Proofs), ∃ v, W v ∧ ∀ j, τ * val (u j ^^ v j) ≤ L.err z u π j)
end Lists

/-- Absolute polynomial size and a simultaneous, distribution-free readout guarantee.
`hc` is just the exact language computed by the supplied circuit at each address. -/
theorem simultaneous : ∃ (t : ℕ) (τ : ℝ), 0 < τ ∧
    ∀ {p M w K : ℕ} {W : Cube p → Prop} {D : Cube p → Cube M}, 0 < M → (∃ v, W v) →
    (∀ v v', W v → W v' → v ≠ v' → (M:ℝ)/4 ≤ dist (D v) (D v')) →
    ∀ C : Fin p → Circuit (M+M) w K,
    (∀ j a, (∃ b, (C j).reject a b = false) ↔ ∃ v, W v ∧ padded (D v) (v j) = a) →
    ∃ L : Lists M p, (∀ j, L.P j + L.R j ≤ (M+M+w+K+1)^t) ∧ L.Joint W D τ := by
  obtain ⟨t,σ,hσ,h⟩ := circuit_pcpp
  refine ⟨t,σ/16,by positivity,?_⟩
  intro p M w K W D hm hW hd C hc
  choose P R T hR hs he ha using fun j => h (by omega : 0 < M+M) (C j)
  let L : Lists M p := ⟨P,R,T,hR⟩
  refine ⟨L,hs,?_,?_⟩
  · intro v hv
    have ok (j) := (hc j _).mpr ⟨v,hv,rfl⟩
    choose b hb using ok
    choose π hπ using fun j => he j _ _ (hb j)
    exact ⟨π, fun j => by simp [L,Lists.err,localRejection,hπ,val]⟩
  · intro z u π
    have find : ∃ v, W v ∧ ∀ y, W y → v ≠ y → (M:ℝ)/8 ≤ dist z (D y) := by
      by_cases good : ∃ v, W v ∧ dist z (D v) < (M:ℝ)/8
      · obtain ⟨v,hv,hv'⟩ := good
        refine ⟨v,hv,fun y hy hn => ?_⟩
        have hg := dist_triangle (D v) z (D y); rw [dist_symm (D v) z] at hg
        linarith [hd v y hv hy hn]
      · push Not at good
        obtain ⟨v,hv⟩ := hW; exact ⟨v,hv,fun y hy _ => good y hy⟩
    obtain ⟨v,hv,hfind⟩ := find
    refine ⟨v,hv,fun j => ?_⟩
    by_cases hj : u j = v j
    · rw [hj,Bool.xor_self,show val false = 0 from rfl,mul_zero]
      exact div_nonneg (sum_nonneg fun _ _ => val_nn _) (by positivity)
    have hb : val (u j ^^ v j) = 1 := by revert hj; cases u j <;> cases v j <;> simp [val]
    rw [hb,mul_one,div_eq_mul_one_div]
    apply ha j _ _ _ (by norm_num)
    intro a b hab
    obtain ⟨y,hy,rfl⟩ := (hc j a).mp ⟨b,hab⟩
    rw [padded_dist,le_div_iff₀ (by positivity)]; push_cast
    by_cases heq : v = y
    · subst y; rw [hb]
      have hn : 0 ≤ dist z (D v) := sum_nonneg fun _ _ => val_nn _
      linarith
    · linarith [hfind y hy heq,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (val_nn (u j ^^ y j))]

def affine (b : ℝ) (a : Fin p → ℝ) (v : Cube p) := b + ∑ j, a j * bit (v j)

/-- Unnormalized mixture: each full objective displacement costs at most
`2 |a j|`. Bounded row mass keeps the total penalty weight bounded. -/
def charge (L : Lists M p) (h b : ℝ) (a : Fin p → ℝ) (z : Cube M) (u : Cube p) (π : L.Proofs) :=
  affine b a u + ∑ j, h * |a j| * L.err z u π j

variable {L : Lists M p}

lemma Lists.Joint.honest (hl : L.Joint W D τ) (v : Cube p) (hv : W v) :
    ∃ π : L.Proofs, ∀ h b a, charge L h b a (D v) v π = affine b a v := by
  obtain ⟨π,hπ⟩ := hl.1 v hv
  exact ⟨π,fun _ _ _ => by simp [charge,hπ]⟩

/-- One decoded vector pays for every affine objective, regardless of its support. -/
theorem Lists.Joint.sound (hl : L.Joint W D τ) {h : ℝ} (hh : 0 ≤ h) (hh' : 2 ≤ h*τ)
    (z : Cube M) (u : Cube p) (π : L.Proofs) :
    ∃ v, W v ∧ ∀ b a, affine b a v ≤ charge L h b a z u π := by
  obtain ⟨v,hv,herr⟩ := hl.2 z u π
  refine ⟨v,hv,fun b a => ?_⟩
  rw [charge,affine,affine,add_assoc,← sum_add_distrib]
  apply add_le_add le_rfl; apply sum_le_sum; intro j _
  have he := mul_le_mul_of_nonneg_left (herr j) (by positivity : 0 ≤ h * |a j|)
  have hm := mul_le_mul_of_nonneg_right hh' (abs_nonneg (a j))
  cases hx : u j <;> cases hy : v j <;> simp [hx,hy,val,bit] at he ⊢ <;>
    nlinarith only [he,hm,le_abs_self (a j),neg_le_abs (a j)]
end LPPCP.Frontier
