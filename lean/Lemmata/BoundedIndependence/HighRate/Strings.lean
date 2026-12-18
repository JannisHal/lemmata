module

public import Lemmata.BoundedIndependence.HighRate.Code
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Lemma 5.4** of the main paper in full generality: for any distinct nodes `v_1, …, v_K` of a
finite field, any serialization and any fixed word `b`, the serialized string
`(bin(P(v_i) + b_i))_i` of a uniformly random polynomial `P` of degree less than `k` is `k`-wise
uniform. The `FixedHost` statement `Projects.uniform` concerns uniform codewords; here the
distribution is over the polynomials themselves, as in the paper, and the argument is the same
translation trick, carried out in the space of polynomials. -/
noncomputable section
open Finset Polynomial
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid
open scoped Classical
namespace HighRate

section Linear
variable {m h k : ℕ} {F V : Type} [_root_.Field F] [AddCommGroup V] [Module F V] [Fintype V]

/-- A linear map that can be prescribed on every set of at most `k` coordinates gives `k`-wise
uniform serialized translates, for every serialization `σ` and every fixed translate `w`. -/
theorem linear_uniform (Φ : V →ₗ[F] Vec F m)
    (hΦ : ∀ T : Finset (Fin m), T.card ≤ k → ∀ g : Vec F m, ∃ P : V, ∀ i ∈ T, Φ P i = g i)
    (σ : Cube (Fin h) ≃ F) (w : Vec F m) :
    UniformTo (fun P : V => asWord σ (Φ P + w)) k := by
  intro s hn hs
  obtain ⟨⟨j, b⟩, hj⟩ := nonempty_iff_ne_empty.mpr hn
  let T := s.image Prod.fst
  have ht : T.card ≤ k := card_image_le.trans hs
  have hj' : j ∈ T := mem_image_of_mem _ hj
  choose L hL using fun a : F => hΦ T ht (fun i => if i = j then a else 0)
  let π := fun a => σ (Fourth.flip b (σ.symm a))
  have hi : Function.Involutive π := by
    intro a
    simp only [π, Equiv.symm_apply_apply, Fourth.flip_twice b _, Equiv.apply_symm_apply]
  let g := fun x : V => Φ x j + w j
  let τ := fun x : V => x + L (π (g x)) - L (g x)
  have he (x : V) (i : Fin m) (hu : i ∈ T) :
      Φ (τ x) i + w i = if i = j then π (g x) else Φ x i + w i := by
    change Φ (x + L _ - L _) i + w i = _
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hL _ i hu, hL _ i hu]
    by_cases h : i = j
    · simp [h, g]
    · simp [h]
  have hg (x : V) : g (τ x) = π (g x) := (he x j hj').trans (ite_eq_left rfl)
  have htau : Function.Involutive τ := by
    intro x
    change τ x + L (π (g (τ x))) - L (g (τ x)) = x
    rw [hg, hi]
    unfold τ
    abel
  apply char_zero _ _ htau.toPerm
  intro x
  change chi s (asWord σ (Φ (τ x) + w)) = _
  refine Eq.trans (b := chi s (Fourth.flip (j, b) (asWord σ (Φ x + w)))) ?_
    (by rw [Fourth.chi_flip, ite_eq_left hj])
  refine prod_congr rfl ?_
  rintro ⟨i, u⟩ hu
  have hh : i ∈ T := mem_image_of_mem _ hu
  simp only [asWord, Pi.add_apply, he _ _ hh]
  by_cases h : i = j
  · subst i
    simp [Fourth.flip, asWord, π, g]
  · simp [Fourth.flip, asWord, h]

end Linear

section Strings
variable {K h k : ℕ} {F : Type} [_root_.Field F] [Fintype F]

instance degreeLTFintype (k : ℕ) : Fintype (degreeLT F k) :=
  Fintype.ofEquiv _ (degreeLTEquiv F k).toEquiv.symm

/-- Evaluation of the polynomials of degree less than `k` at nodes `v`. -/
def evalNodes (v : Fin K → F) (k : ℕ) : degreeLT F k →ₗ[F] Vec F K where
  toFun p := fun i => p.val.eval (v i)
  map_add' p q := by funext i; simp
  map_smul' c p := by funext i; simp

omit [Fintype F] in
/-- Interpolation at distinct nodes prescribes the values on every set of at most `k` nodes. -/
lemma evalNodes_onto {v : Fin K → F} (hv : Function.Injective v) :
    ∀ T : Finset (Fin K), T.card ≤ k → ∀ g : Vec F K,
      ∃ P : degreeLT F k, ∀ i ∈ T, evalNodes v k P i = g i := by
  intro T hT g
  let p := Lagrange.interpolate T (fun i => v i) g
  have hinj : Set.InjOn (fun i => v i) (T : Set (Fin K)) := fun a _ b _ hab => hv hab
  have hd : p.degree < k := (Lagrange.degree_interpolate_lt g hinj).trans_le (by exact_mod_cast hT)
  refine ⟨⟨p, mem_degreeLT.mpr hd⟩, fun i hi => ?_⟩
  exact Lagrange.eval_interpolate_at_node g hinj hi

/-- **Lemma 5.4.** For distinct nodes `v`, any serialization `σ` and any fixed word `b`, the
serialized string `(σ⁻¹(P(v_i) + b_i))_i` of a uniformly random polynomial `P` of degree less
than `k` is `k`-wise uniform. -/
theorem rs_strings {v : Fin K → F} (hv : Function.Injective v) (σ : Cube (Fin h) ≃ F)
    (b : Vec F K) :
    UniformTo (fun P : degreeLT F k => asWord σ (fun i => P.val.eval (v i) + b i)) k :=
  linear_uniform (evalNodes v k) (evalNodes_onto hv) σ b

end Strings

end HighRate
