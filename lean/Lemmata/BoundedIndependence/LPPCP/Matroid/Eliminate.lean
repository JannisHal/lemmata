module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Row elimination using a point and a dictionary of directions. At each row
we pivot on the first nonzero image in the dictionary, updating the point and
all directions. There is no search over vectors in the ambient space. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Bases.Eliminate
variable {F V ι R : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

structure State (ι V : Type) where
  point : V
  dir : ι → V

def start (B : Module.Basis ι F V) : State ι V := ⟨0,B⟩

def step (s : State ι V) (f : V →ₗ[F] F) (b : F) : State ι V := by
  classical
  exact match univ.toList.find? (fun i => decide (f (s.dir i) ≠ 0)) with
    | none => s
    | some i =>
      let v := s.dir i
      ⟨s.point + ((b - f s.point) / f v) • v,
        fun j => s.dir j - (f (s.dir j) / f v) • v⟩

def Covers (s : State ι V) (x : V) : Prop := ∀ g : V →ₗ[F] F,
  (∀ i, g (s.dir i) = 0) → g x = g s.point

def Holds (s : State ι V) (g : V →ₗ[F] F) (b : F) : Prop :=
  g s.point = b ∧ ∀ i, g (s.dir i) = 0

omit [Fintype ι] in
lemma initial (B : Module.Basis ι F V) (x : V) : Covers (F := F) (start B) x := by
  intro g h
  have he : g = 0 := B.ext fun i => h i
  simp [he]

lemma update {s : State ι V} {x : V} {f : V →ₗ[F] F} {b : F}
    (hs : Covers (F := F) s x) (hx : f x = b) :
    Covers (F := F) (step s f b) x ∧ Holds (step s f b) f b ∧
      ∀ (g : V →ₗ[F] F) (c : F), Holds s g c → Holds (step s f b) g c := by
  classical
  unfold step
  split
  next he =>
    have hz (i) : f (s.dir i) = 0 := by
      simpa using List.find?_eq_none.mp he i (by simp)
    exact ⟨hs,⟨(hs f hz).symm.trans hx,hz⟩,fun _ _ h => h⟩
  next i he =>
    have hv : f (s.dir i) ≠ 0 := by simpa using List.find?_some he
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · intro g hg
      have h := hs (g - (g (s.dir i) / f (s.dir i)) • f) (by
        intro j
        have hj := hg j
        simp only [map_sub,map_smul,smul_eq_mul] at hj
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
        rw [sub_eq_zero.mp hj]; ring)
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hx] at h
      simp only [map_add,map_smul,smul_eq_mul]
      rw [← sub_add_cancel (g x) (g (s.dir i) / f (s.dir i) * b),h]; ring
    · simp [div_mul_cancel₀ _ hv]
    · intro j; simp [div_mul_cancel₀ _ hv]
    · rintro g c ⟨hg,hz⟩; constructor <;> simp [hg,hz]

variable (A : R → V →ₗ[F] F) (b : R → F)

def run (s : State ι V) (l : List R) : State ι V :=
  l.foldl (fun t r => step t (A r) (b r)) s

lemma invariant {x : V} (hx : ∀ r, A r x = b r) (l : List R) (s : State ι V)
    (hs : Covers (F := F) s x) :
    (∀ r ∈ l, Holds (run A b s l) (A r) (b r)) ∧
    ∀ (g : V →ₗ[F] F) c, Holds s g c → Holds (run A b s l) g c := by
  induction l generalizing s with
  | nil => exact ⟨by simp,fun _ _ h => h⟩
  | cons r l ih =>
    obtain ⟨h,h₁,h₂⟩ := update hs (hx r)
    obtain ⟨ha,hb⟩ := ih _ h
    refine ⟨fun i hi => ?_,fun g c hg => hb g c (h₂ g c hg)⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hb _ _ h₁
    · exact ha i hi

variable [Fintype R]

def solve (B : Module.Basis ι F V) : V := (run A b (start B) univ.toList).point

theorem correct (B : Module.Basis ι F V) (hx : ∃ x, ∀ r, A r x = b r) :
    ∀ r, A r (solve A b B) = b r := by
  obtain ⟨x,hx⟩ := hx
  exact fun r => ((invariant A b hx univ.toList _ (initial B x)).1 r (by simp)).1

end LPPCP.Bases.Eliminate
