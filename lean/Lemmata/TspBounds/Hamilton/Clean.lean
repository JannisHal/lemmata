module

public import Lemmata.TspBounds.Hamilton.Protected
public import Lemmata.TspBounds.Hamilton.Turns

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Clean rows have degree two. In any invariant cut, the two active
X,Y ends have the colour of the marked city. A nonempty piece has
an active end. The small finite test uses one colour per tie. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)

namespace Row

def shade (w : Bits × Bits) (k : Fin 12) := tie ((false,false,false),w) (atTie k)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma cut_table (x y z : Bool) (w : Bits × Bits) (h : (x ^^ y ^^ z) = false)
    (hs : ∀ a, rail (selected x y z) a = true → shade w (start a) = shade w (start a + 1)) :
    (∀ c : Fin 3, ∀ o : Bool, external (clean x y z) (side c o) = true →
      shade w (side c o) = shade w (if c = 2 then 6 else 1)) ∧
    (∀ k, shade w k = true → shade w 1 = true ∨ (z = true ∧ shade w 6 = true)) := by
  revert x y z w h hs
  decide +kernel

lemma cut (x y z : Bool) (f : Fin 12 → Prop) (h : (x ^^ y ^^ z) = false)
    (hs : ∀ a, rail (selected x y z) a = true → (f (start a) ↔ f (start a + 1)))
    (ht : ∀ a, f (left a) ↔ f (right a)) :
    (∀ c : Fin 3, ∀ o : Bool, external (clean x y z) (side c o) = true →
      (f (side c o) ↔ f (if c = 2 then 6 else 1))) ∧
    (∀ k, f k → f 1 ∨ (z = true ∧ f 6)) := by
  classical
  let w := ((decide (f 0),decide (f 1),decide (f 2)),(decide (f 3),decide (f 5),decide (f 6)))
  have he (k) : shade w k = true ↔ f k := by
    have h₀ : f 0 ↔ f 7 := ht 0
    have h₁ : f 1 ↔ f 4 := ht 1
    have h₂ : f 2 ↔ f 9 := ht 2
    have h₃ : f 3 ↔ f 8 := ht 3
    have h₄ : f 5 ↔ f 10 := ht 4
    have h₅ : f 6 ↔ f 11 := ht 5
    fin_cases k <;> simp [shade,atTie,tie,w,h₀,h₁,h₂,h₃,h₄,h₅]
  have hw (a) (ha : rail (selected x y z) a = true) :
      shade w (start a) = shade w (start a + 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [he,he,hs a ha]
  have hh := cut_table x y z w h hw
  constructor
  · intro c o he'
    rw [← he,← he (if c = 2 then 6 else 1),hh.1 c o he']
  · simpa only [he] using hh.2

end Row

namespace Network
variable {I V : Type} [DecidableEq V] (P : Network I V) (u : Cube V)

def seed (i : I) := selected (P.pattern (P.yes u) (P.incoming u) i).1.1
  (P.pattern (P.yes u) (P.incoming u) i).2.1.1
  (P.pattern (P.yes u) (P.incoming u) i).2.2.1

def picked : Plain I → ℕ :=
  Sum.elim (fun a => (rail (P.seed u a.1) a.2).toNat) (fun p => (P.incoming u p).toNat)

def factor (s : Tie I → Strip) := Bundle.put s (P.picked u)

lemma seed_eq {x y z} {i : I} (hm : P.pattern (P.yes u) (P.incoming u) i = clean x y z) :
    P.seed u i = selected x y z := by rw [seed,hm]; rfl

variable [Fintype I] [DecidableEq I]

lemma two (σ : Equiv.Perm I) (s : Tie I → Strip) (v : City s) :
    (P.road (P.yes u) σ s).deg (P.factor u s) v = 2 := by
  rcases v with ⟨i,k⟩|⟨a,x⟩
  · rw [road,factor,Bundle.core_put]
    have he := P.degree (P.yes u) σ (fun a => rail (P.seed u a.1) a.2)
      (P.incoming u) (fun _ => true) i k
    rw [core,deg_join] at he
    have ht : (P.frame (P.yes u)).deg (P.picked u) (i,k) +
        (ties σ).deg (fun _ => 1) (i,k) =
        localDeg (rail (P.seed u i)) (P.pattern (P.yes u) (P.incoming u) i)
          (fun _ => true) k := he
    obtain ⟨x,y,z,_,hm⟩ := P.clean_at u i
    rw [ht,P.seed_eq u hm,hm,clean_degree]
  · exact Bundle.inner_put _ _ _ _ _ _

end Network
end Hamilton
