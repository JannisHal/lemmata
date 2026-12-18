module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Skeleton
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
On the first two colors, a wire runs from the outgoing port at one
row to the incoming port exactly one layer later. Color two is reserved
and always carries zero. No restriction is needed at an unused end.
-/

namespace Layered
variable {H : Type} [Group H] {l n g : ℕ} (A : Alphabet H g) (ω : Draws H l n)

def depth (j : Row H l n) := 2*j.1.1.2.val + j.1.1.1.toNat
def send (b : Bool) : Color := if b then 0 else 1
def recv (b : Bool) : Color := if b then 1 else 0

def parent (j : Row H l n) : Row H l n :=
  let a := port A ω j (recv j.1.1.1)
  site A ω ((order H l n).prev a.1,true)

omit [Group H] in
lemma depth_lt (j : Row H l n) : depth j < 2*l := by
  unfold depth
  have hh := j.1.1.2.isLt
  cases j.1.1.1 <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

lemma wire_levels (i : Fin l) (hi : prior i ≠ i) (c : Color) (hc : c ≠ 2) :
    let a := slot l c (true,prior i)
    let b := slot l c (false,i)
    send a.1 = c ∧ recv b.1 = c ∧
    2*b.2.val+b.1.toNat = 2*a.2.val+a.1.toNat + 1 := by
  have he := up i hi
  fin_cases c <;> simp [slot,shift,send,recv,-finRotate_apply,rotate_prior i hi] at hc ⊢
  omega

lemma relay {a b : Side (Tile H l n)} (h : (order H l n).forward a b)
    (hc : a.1.1.1 ≠ 2) :
    send (site A ω a).1.1.1 = a.1.1.1 ∧ recv (site A ω b).1.1.1 = b.1.1.1 ∧
    depth (site A ω b) = depth (site A ω a) + 1 ∧
    parent A ω (site A ω b) = site A ω a := by
  obtain ⟨⟨v,i⟩,s⟩ := b
  obtain ⟨⟨w,j⟩,t⟩ := a
  change t = true ∧ s = false ∧ (v,prior i) = (w,j) ∧ (w,j) ≠ (v,i) at h
  obtain ⟨rfl,rfl,he,hn⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨ha,hb,hd⟩ := wire_levels i (fun h => hn (Prod.ext rfl h)) v.1 hc
  refine ⟨ha,hb,hd,?_⟩
  let z : Side (Tile H l n) := ((v,i),false)
  have he : recv (site A ω z).1.1.1 = z.1.1.1 := hb
  unfold parent
  rw [he,port_site]
  rfl

def carry (x : Cube (Row H l n)) : ℕ → Row H l n → Bool
  | 0, _ => false
  | k+1, j => x (parent A ω j) ^^ carry x k (parent A ω j)

def useBit (b t x : Bool) (c : Color) : Bool :=
  if c = 2 then false else if c = send b then x ^^ t else t

lemma uses : ∀ b t x, parity univ (useBit b t x) = x := by decide +kernel

lemma sends : ∀ b t x, useBit b t x (send b) = (x ^^ t) := by decide +kernel
lemma receives : ∀ b t x, useBit b t x (recv b) = t := by decide +kernel

def labelAt (x : Cube (Row H l n)) (j : Row H l n) :=
  useBit j.1.1.1 (carry A ω x (depth j) j) (x j)

def labels (x : Cube (Row H l n)) (a : Side (Tile H l n)) :=
  labelAt A ω x (site A ω a) a.1.1.1

lemma forward_signal (x : Cube (Row H l n)) {a b : Side (Tile H l n)}
    (h : (order H l n).forward a b) : labels A ω x a = labels A ω x b := by
  unfold labels labelAt
  by_cases hc : a.1.1.1 = 2
  · have hh : b.1.1.1 = 2 := (congrArg Prod.fst (along A ω h).2.symm).trans hc
    simp [hc,hh,useBit]
  obtain ⟨ha,hb,hd,he⟩ := relay A ω h hc
  rw [← ha,← hb,sends,receives,hd,carry,he]

lemma signals [DecidableEq H] (hg : 2 ≤ g) (x : Cube (Row H l n)) :
    (plan A ω hg).Signals x (labels A ω x) := by
  constructor
  · intro j
    change parity univ (fun c => labels A ω x (port A ω j c)) = x j
    simp only [labels,site_port]
    exact uses _ _ _
  · intro a b h
    rcases h with h|h
    · exact forward_signal A ω x h
    · exact (forward_signal A ω x h).symm

end Layered

end FixedHost.Rank.Paired
