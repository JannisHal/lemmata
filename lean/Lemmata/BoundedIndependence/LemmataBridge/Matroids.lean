module

public import Lemmata.BoundedIndependence.LemmataBridge.Core
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Polytope

/-! Concrete Lemmata statements for the two verified Reed--Solomon families.
These are the standalone rates, not the paper's new general subset decoder. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter LPPCP LPPCP.Bases Lemmata.ExtendedFormulations
open scoped Classical
namespace LemmataBridge

/-- Parametrize a free affine subspace by its direction. This translation
neither assumes a rational realization nor charges for the equations. -/
theorem extension_xc {E : Type} {P : Set (E → ℝ)} {a : ℝ} (h : ExtensionLB P a) :
    (⌈a⌉₊ : ℕ∞) ≤ xc P := by
  apply enat_le_of_forall_nat
  intro r hr
  obtain ⟨d,L,s,π,hπ⟩ := xc_le_iff.mp hr
  apply ENat.natCast_le_natCast.mpr
  apply Nat.ceil_le.mpr
  rw [← Fintype.card_fin r]
  by_cases hn : (L : Set (Fin d → ℝ)).Nonempty
  · obtain ⟨p,hp⟩ := hn
    let f : L.direction →ᵃ[ℝ] (Fin d → ℝ) :=
      L.direction.subtype.toAffineMap + AffineMap.const ℝ L.direction p
    apply h (Fin r) Empty L.direction (fun i => (s i).comp f) Empty.elim (π.comp f)
    unfold IsExtension at hπ
    rw [← hπ]
    ext y
    constructor
    · rintro ⟨z,⟨hs,_⟩,rfl⟩
      exact ⟨f z,⟨AffineSubspace.vadd_mem_of_mem_direction z.property hp,hs⟩,rfl⟩
    · rintro ⟨z,⟨hz,hs⟩,rfl⟩
      let w : L.direction := ⟨z-p,AffineSubspace.vsub_mem_direction hz hp⟩
      have hw : f w = z := sub_add_cancel z p
      refine ⟨w,⟨fun i => ?_,fun j => nomatch j⟩,?_⟩
      · change 0 ≤ s i (f w); rw [hw]; exact hs i
      · change π (f w) = π z; rw [hw]
  · apply h (Fin r) Unit (Fin d → ℝ) s (fun _ => AffineMap.const ℝ _ 1) π
    unfold IsExtension at hπ
    rw [← hπ]
    ext y
    constructor
    · rintro ⟨z,⟨_,hz⟩,_⟩
      exact (one_ne_zero (hz ())).elim
    · rintro ⟨z,⟨hz,_⟩,_⟩
      exact (hn ⟨z,hz⟩).elim

/-- Exact extensions, with the ground cardinality in the exponent. -/
theorem binary_xc {r : ℝ} (hr : r < 1/6) : ∀ᶠ n : ℕ in atTop,
    let L := Real.exp (((Fintype.card (Ground (RS.M n)):ℝ)/2)^r/8192)
    (⌈L⌉₊ : ℕ∞) ≤ xc (basePolytope (RS.family n).M) ∧
    (⌈L⌉₊ : ℕ∞) ≤ xc (independencePolytope (RS.family n).M) := by
  filter_upwards [RS.polytopes hr] with n hn
  exact ⟨extension_xc hn.1,extension_xc hn.2⟩

open RS RS.Large in
theorem large_xc : ∀ᶠ n : ℕ in atTop,
    let L := Real.exp ((Fintype.card (Point (GF n) (Large.rank n)):ℝ)^(1/14:ℝ)/16384)
    (⌈L⌉₊ : ℕ∞) ≤ xc (basePolytope (Large.family n)) ∧
    (⌈L⌉₊ : ℕ∞) ≤ xc (independencePolytope (Large.family n)) := by
  filter_upwards [Large.polytopes] with n hn
  exact ⟨extension_xc hn.1,extension_xc hn.2⟩

/-- If every row is sound, restricting the public problem slack back to the
original row names loses no inequalities. -/
theorem maximum_fcLP {X Y : Type} (f : X → Y → ℝ) (C Sd : X → ℝ) {a : ℝ}
    (sound : ∀ x y, f x y ≤ Sd x) (h : Requires (fun x y => C x - f x y) a) :
    (⌈a⌉₊ : ℕ∞) ≤ fcLP 1 f C Sd := by
  apply allRows_fcLP one_ne_zero f C Sd (fun x y => by simpa using sound x y)
  simpa only [one_mul] using h

open RS RS.Large in
/-- Approximation on *all* independent sets with binary center weights. -/
theorem large_fcLP {α : ℝ} (ha : 1 ≤ α) (ha' : α < 2) : ∀ᶠ n : ℕ in atTop,
    let f := fun x I => (payoff (locations n) (shape n) x I : ℝ)
    let s := (Large.rank n : ℝ) - K n
    (⌈amount n⌉₊ : ℕ∞) ≤ fcLP 1 f (fun _ => α*s) (fun _ => s) := by
  filter_upwards [below_two ha ha'] with n hn
  apply maximum_fcLP _ _ _ _ hn.2
  intro x I
  rw [← Nat.cast_sub (show K n ≤ Large.rank n by unfold Large.rank; omega)]
  exact_mod_cast upper (locations n) (shape n) x I

end LemmataBridge
