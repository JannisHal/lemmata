module

public import Lemmata.TspBounds.Hamilton.Decode

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A protected cycle in one unmarked row gives a genuine closed
region of the compressed graph. No used wire can leave that region. -/
noncomputable section
namespace Hamilton.Network
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)

set_option maxHeartbeats 3000000 in
lemma plugs_at (x y r : Bits) (c : Fin 3) (o : Bool) :
    external (plugs r x y) (side c (bit r c ^^ o)) =
      if o then bit y c else bit x c := by
  revert x y r c o
  decide +kernel

variable {I V : Type} (P : Network I V) (b : Cube I)

lemma external_at (z : Cube (Port I)) (p : Port I) (o : Bool) :
    external (P.pattern b z p.1) (P.contact b p o).2 = if o then z (P.next p) else z p := by
  simp only [contact,pattern,plugs_at,bit_gather,Prod.mk.eta,Function.comp_apply]

variable (σ : Equiv.Perm I) (r : Cube (Rail I)) (z : Cube (Port I)) (t : Cube (Tie I))
variable {P b σ r z t} {i : I} {u : Seed}

structure Fits (P : Network I V) (b : Cube I) (σ : Equiv.Perm I)
    (r : Cube (Rail I)) (z : Cube (Port I)) (t : Cube (Tie I)) (i : I) (u : Seed) : Prop where
  fixed : σ i = i
  rails : (fun j => r (i,j)) = rail u
  ties : (fun j => t (i,j)) = tie u
  mask : P.pattern b z i = Row.mask u

lemma Fits.stable (h : P.Fits b σ r z t i u) (f : Fin 12 → Bool)
    (hf : closed u f) :
    (P.core b σ).Stable (read r z t) (fun v => v.1 = i ∧ f v.2 = true) := by
  rintro ((⟨j,a⟩|p)|⟨j,a⟩) he
  · change (j = i ∧ f (Row.start a) = true) ↔ (j = i ∧ f (Row.start a + 1) = true)
    by_cases hj : j = i
    · subst j
      have ha : rail u a = true := by
        change 0 < (r (i,a)).toNat at he
        rw [← h.rails]; exact (by decide : ∀ a : Bool, 0 < a.toNat → a = true) _ he
      rw [hf.1 a ha]
    · simp [hj]
  · have hn (q : Port I) (o : Bool) (hq : (if o then P.next q else q) = p) :
        ¬ ((P.contact b q o).1 = i ∧ f (P.contact b q o).2 = true) := by
      rintro ⟨eq,hf'⟩
      change q.1 = i at eq
      have hmask : P.pattern b z q.1 = Row.mask u := eq.symm ▸ h.mask
      have ha := P.external_at b z q o
      rw [hmask,(hf.2.2 _ hf').1,← apply_ite z,hq] at ha
      change 0 < (z p).toNat at he
      rw [← ha] at he
      exact Nat.lt_irrefl _ he
    exact iff_of_false (hn p false rfl) (hn _ true (P.next.apply_symm_apply p))
  · change (((if a = 1 then σ.symm j else j) = i) ∧ f (left a) = true) ↔
      (j = i ∧ f (right a) = true)
    have hx : (if a = 1 then σ.symm j else j) = i ↔ j = i := by
      split
      · rw [Equiv.symm_apply_eq,h.fixed]
      · rfl
    rw [hx]
    by_cases hj : j = i
    · subst j
      have ha : tie u a = true := by
        change 0 < (t (i,a)).toNat at he
        rw [← h.ties]; exact (by decide : ∀ a : Bool, 0 < a.toNat → a = true) _ he
      rw [hf.2.1 a ha]
    · simp [hj]

variable [Fintype I] [DecidableEq I]

lemma Fits.degree (h : P.Fits b σ r z t i u) (k : Fin 12) :
    (P.core b σ).deg (read r z t) (i,k) = if Row.hole u k then 0 else 2 := by
  rw [P.unshifted b σ r z t i h.fixed,h.rails,h.ties,h.mask,local_degree]

def localCost (P : Network I V) (b : Cube I) (σ : Equiv.Perm I)
    (r : Cube (Rail I)) (z : Cube (Port I)) (t : Cube (Tie I)) (i : I) :=
  (∑ k, (P.core b σ).hole (read r z t) (i,k)) + ∑ a, if (t (i,a)).toNat = 0 then 2 else 0

lemma Fits.cost (h : P.Fits b σ r z t i u) :
    P.localCost b σ r z t i = Row.empty u := by
  have ht (a) : (t (i,a)).toNat = 0 ↔ (!tie u a) = true := by
    rw [← h.ties]; simp
  have hh (k) : (P.core b σ).hole (read r z t) (i,k) = if Row.hole u k then 1 else 0 := by
    rw [Road.hole,h.degree]
    split <;> simp_all
  simp [localCost,hh,ht,Row.empty,← sum_filter,mul_comm]

lemma Fits.bill (h : P.Fits b σ r z t i u) :
    ∃ B : Core I → Prop, (P.core b σ).Stable (read r z t) B ∧
      (∀ x, B x → x.1 = i) ∧ price (P.pattern b z i) ≤
        P.localCost b σ r z t i + (P.core b σ).credit (read r z t) B := by
  rw [h.cost,h.mask]
  rcases row_certificate u with he|⟨he,h₁,hf⟩
  · exact ⟨fun _ => False,fun _ _ => Iff.rfl,fun _ hx => hx.elim,by omega⟩
  let B (v : Core I) := v.1 = i ∧ loopCity u v.2 = true
  have hp : (P.core b σ).paid (read r z t) B := by
    refine ⟨(i,1),⟨rfl,h₁⟩,?_⟩
    rw [h.degree,(hf.2.2 1 h₁).2]; decide
  exact ⟨B,h.stable _ hf,fun _ hx => hx.1,by rw [credit_eq hp]; exact he⟩

end Hamilton.Network
