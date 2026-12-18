module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Sharp
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
A sufficient condition for testing the capped sets by interpolation.
It uses only finite linear spaces and coordinatewise multiplication.
The condition is independent of the random-table construction.
-/
variable {m h r : ℕ} {E F : Type} [DecidableEq E]

abbrev Vec (F : Type) (m : ℕ) := Fin m → F

def transversal (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F) (f : Vec F m) : Finset E :=
  univ.image fun i => e (i,σ.symm (f i))

def asWord (σ : Cube (Fin h) ≃ F) (f : Vec F m) : Cube (Bits m h) :=
  fun i => σ.symm (f i.1) i.2

lemma asRow (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F) (f : Vec F m) :
    transversal e σ f = row e (asWord σ f) := rfl

lemma hits (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F) (f : Vec F m) (W : Finset E) :
    (W ∩ transversal e σ f).card =
      (univ.filter (fun i => e (i,σ.symm (f i)) ∈ W)).card := by
  let z := asWord σ f
  change (W ∩ univ.image (place e z)).card = _
  rw [inter_comm,← filter_mem_eq_inter,filter_image,
    card_image_of_injective _ (place_inj _ _)]
  rfl

variable [_root_.Field F]

lemma vanishes [Fintype F] (D : Submodule F (Vec F m)) (S : Finset (Fin m))
    (hD : Fintype.card F^S.card < Nat.card D) :
    ∃ d ∈ D, d ≠ 0 ∧ ∀ i ∈ S, d i = 0 := by
  classical
  let g : D → S → F := fun d i => d.val i.val
  have he : Fintype.card (S → F) < Fintype.card D := by
    rw [Fintype.card_fun,Fintype.card_coe]
    simpa only [Nat.card_eq_fintype_card] using hD
  obtain ⟨x,y,hxy,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g he
  refine ⟨x.val-y.val,D.sub_mem x.property y.property,
    fun hn => hxy (Subtype.ext (sub_eq_zero.mp hn)),?_⟩
  intro i hi
  exact sub_eq_zero.mpr (congrFun heq ⟨i,hi⟩)

structure Spaces (F : Type) [_root_.Field F] (m r : ℕ) where
  code : Submodule F (Vec F m)
  aux : Submodule F (Vec F m)
  prod : Submodule F (Vec F m)
  inside : aux ≤ prod
  multiply : ∀ f ∈ code, ∀ d ∈ aux, f*d ∈ prod
  enough : ∀ s : ℕ, s+r < m → Nat.card F^s < Nat.card aux
  zero : ∀ q ∈ prod, ∀ S : Finset (Fin m), r < S.card → (∀ i ∈ S, q i = 0) → q = 0
  recover : ∀ f ∈ code, ∀ d ∈ aux, d ≠ 0 → f*d = 0 → f = 0

namespace Spaces
variable (L : Spaces F m r) (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F)
    (W : Finset E)

def Violation (f : Vec F m) : Prop := f ∈ L.code ∧ r < (W ∩ transversal e σ f).card

def Solution (q d : Vec F m) : Prop :=
  q ∈ L.prod ∧ d ∈ L.aux ∧ d ≠ 0 ∧
  ∀ i z, e (i,z) ∈ W → q i = σ z * d i

def extras (f : Vec F m) : Finset (Fin m) :=
  (univ.filter (fun p : Grid m h => e p ∈ W \ transversal e σ f)).image Prod.fst

omit [_root_.Field F] in
lemma extras_le (f : Vec F m) :
    (extras e σ W f).card ≤ (W \ transversal e σ f).card := by
  refine card_image_le.trans (card_le_card_of_injOn e ?_ e.injective.injOn)
  intro x hx
  exact (mem_filter.mp hx).2

end Spaces


namespace Spaces
variable {L : Spaces F m r} {e : Grid m h ↪ E} {σ : Cube (Fin h) ≃ F}
    {W : Finset E} {f q d : Vec F m}

lemma solve [Fintype F] (hW : W.card ≤ m) (hf : L.Violation e σ W f) :
    ∃ q d, L.Solution e σ W q d := by
  have he := extras_le e σ W f
  have hc := card_sdiff_add_card_inter W (transversal e σ f)
  have hz : (extras e σ W f).card+r < m := by have := hf.2; omega
  have hh := L.enough _ hz
  rw [Nat.card_eq_fintype_card (α := F)] at hh
  obtain ⟨d,hd,hn,hv⟩ := vanishes L.aux (extras e σ W f) hh
  refine ⟨f*d,d,L.multiply f hf.1 d hd,hd,hn,?_⟩
  intro i z hi
  by_cases h : e (i,z) ∈ transversal e σ f
  · have he : σ.symm (f i) = z := by
      simpa [transversal] using h
    rw [← he,Equiv.apply_symm_apply]
    rfl
  · have hu : i ∈ extras e σ W f := mem_image.mpr
      ⟨(i,z),mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hi,h⟩⟩,rfl⟩
    simp [hv i hu]

lemma identity (hf : L.Violation e σ W f) (hs : L.Solution e σ W q d) :
    q = f*d := by
  have hh := hf.2
  rw [hits] at hh
  apply sub_eq_zero.mp
  apply L.zero _ (L.prod.sub_mem hs.1 (L.multiply _ hf.1 _ hs.2.1)) _ hh
  intro i hi
  rw [Pi.sub_apply,hs.2.2.2 i _ (mem_filter.mp hi).2,Equiv.apply_symm_apply,
    Pi.mul_apply,sub_self]

lemma unique (hd : d ∈ L.aux) (hn : d ≠ 0) {g : Vec F m}
    (hf : f ∈ L.code) (hg : g ∈ L.code) (he : f*d = g*d) : f = g := by
  exact sub_eq_zero.mp (L.recover _ (L.code.sub_mem hf hg) d hd hn
    (by rw [sub_mul,he,sub_self]))

/-- After any nontrivial interpolation solution, recovering the
message requires only the linear system q = f*d with d fixed. -/
theorem arbitrary_solution (hs : L.Solution e σ W q d)
    (hf : f ∈ L.code) (he : q = f*d) :
    (∃ g, L.Violation e σ W g) ↔ r < (W ∩ transversal e σ f).card := by
  constructor
  · rintro ⟨g,hg⟩
    have hh := unique hs.2.1 hs.2.2.1 hf hg.1 (he.symm.trans (identity hg hs))
    rw [hh]
    exact hg.2
  · exact fun h => ⟨f,hf,h⟩

end Spaces

end FixedHost.Rank.SplitMatroid
