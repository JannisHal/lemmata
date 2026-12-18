module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Nested
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Use the unshifted code as the defining capped sets, and a disjoint
coset for bases. The finite-set test decides independence in the
corresponding Mathlib matroid, including on arbitrary padded elements.
-/
variable {m h a r k : ℕ} {E F : Type} [DecidableEq E] [_root_.Field F]

lemma Rules.isIndep [Fintype E] {X : Type} (G : Rules E X)
    (h : ∃ B, G.Base B) (W : Finset E) :
    (G.realize h).Indep W ↔ G.Indep W := by
  rw [Matroid.indep_iff]
  constructor
  · rintro ⟨B,hb,hs⟩
    obtain ⟨B',hb',rfl⟩ := (show G.BaseSet B from hb)
    exact hb'.indep.sub (coe_subset.mp hs)
  · intro hi
    obtain ⟨B,hb,hs⟩ := G.full hi h
    exact ⟨B,(G.isBase _ _).mpr hb,coe_subset.mpr hs⟩

namespace Nested
variable (A : Nested F m r a k) (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F)

def rules : Rules E A.code where
  rank := m
  flat x := transversal e σ x.val
  cap _ := r
  separate x y hxy := by
    rw [asRow,asRow,row_inter]
    have hn : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
    exact (Nat.add_le_add_right
      (A.agreement σ (A.sub x.property) (A.sub y.property) hn) _).trans A.separate

lemma shifted (y : A.code) : (A.rules e σ).Base (transversal e σ (y.val+A.shift)) := by
  refine ⟨row_card e (asWord σ (y.val+A.shift)),?_⟩
  intro x
  change (transversal e σ _ ∩ transversal e σ x.val).card ≤ r
  rw [inter_comm,asRow,asRow,row_inter]
  exact (A.agreement σ (A.sub x.property) (A.plus.add_mem (A.sub y.property) A.member)
    (A.different x y)).trans (by have := A.separate; have := A.short; omega)

lemma exists_base : ∃ B, (A.rules e σ).Base B := ⟨_,A.shifted e σ 0⟩

variable [Fintype E]

def matroid : Matroid E := (A.rules e σ).realize (A.exists_base e σ)

@[simp] lemma whole : (A.matroid e σ).E = Set.univ := rfl

lemma base (y : A.code) : (A.matroid e σ).IsBase (transversal e σ (y.val+A.shift)) :=
  ((A.rules e σ).isBase _ _).mpr (A.shifted e σ y)

theorem caps [Fintype A.code] : UniformCaps (A.matroid e σ) := by
  refine ⟨A.code,inferInstance,A.rules e σ,A.exists_base e σ,r,rfl,?_,?_,?_⟩
  · change r < m
    have := A.short
    omega
  · change m ≤ r+r
    have := A.separate
    omega
  · exact fun x => ⟨rfl,row_card e (asWord σ x.val)⟩

theorem independence [Fintype F] (W : Finset E)
    {first : Option (Vec F m × Vec F m)} {second : Option (Vec F m)}
    (h1 : Answer (A.spaces.First e σ W) first)
    (h2 : ∀ z, first = some z → Answer (A.spaces.Second z) second) :
    Spaces.pass (r := r) e σ W first second ↔ (A.matroid e σ).Indep W := by
  rw [A.spaces.test e σ W h1 h2,matroid,Rules.isIndep]
  change (W.card ≤ m ∧ ∀ f ∈ A.code, (W ∩ transversal e σ f).card ≤ r) ↔
    W.card ≤ m ∧ ∀ x : A.code, (W ∩ transversal e σ x.val).card ≤ r
  simp only [Subtype.forall]

end Nested

end FixedHost.Rank.SplitMatroid
