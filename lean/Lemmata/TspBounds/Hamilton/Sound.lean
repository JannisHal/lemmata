module

public import Lemmata.TspBounds.Hamilton.Protected
public import Lemmata.TspBounds.Hamilton.Read

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! No assumption on the structure of an adversarial tour apart from
the cyclic order. Marked rows can cost the full cap of forty. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)
variable {I V : Type} [Fintype I] [DecidableEq I]

namespace Network

omit [Fintype I] [DecidableEq I] in
lemma as_bits (p : Short I → ℕ) (hp : ∀ a, p a ≤ 1) :
    ∃ r z t, p = read r z t := by
  let f (a : Short I) := decide (p a = 1)
  have he (a) : p a = (f a).toNat := by
    have := hp a
    by_cases h : p a = 1
    · simp [f,h]
    · have h0 : p a = 0 := by omega
      simp [f,h0]
  refine ⟨fun a => f (.inl (.inl a)),fun a => f (.inl (.inr a)),fun a => f (.inr a),?_⟩
  funext a
  rcases a with (a|a)|a <;> exact he _

variable {P : Network I V} {b : Cube I} {σ : Equiv.Perm I} {s : Tie I → Strip}
variable {r : Cube (Rail I)} {z : Cube (Port I)} {t : Cube (Tie I)}

lemma find_regions (J : Finset I) (fix : ∀ i, i ∉ J → σ i = i)
    (he : ∀ v, Even ((P.core b σ).deg (read r z t) v)) :
    ∃ B : I → Core I → Prop, (∀ i, (P.core b σ).Stable (read r z t) (B i)) ∧
      (∀ j k x, B j x → B k x → j = k) ∧
      ∑ i, price (P.pattern b z i) ≤ (∑ i, P.localCost b σ r z t i) +
        (∑ i, (P.core b σ).credit (read r z t) (B i)) + 40 * J.card := by
  have aux (i : I) : ∃ f : Core I → Prop, (P.core b σ).Stable (read r z t) f ∧
      (∀ x, f x → x.1 = i) ∧ price (P.pattern b z i) ≤
        P.localCost b σ r z t i + (P.core b σ).credit (read r z t) f +
        (if i ∈ J then 40 else 0) := by
    by_cases hi : i ∈ J
    · refine ⟨fun _ => False,fun _ _ => Iff.rfl,fun _ h => h.elim,?_⟩
      rw [ite_eq_left hi]; have := price_le (P.pattern b z i); omega
    · have hf := fix i hi
      have hh := decoded (fun j => r (i,j)) (P.pattern b z i) (fun j => t (i,j)) (fun k => by
        rw [← P.unshifted b σ r z t i hf k]; exact he _)
      have fit : P.Fits b σ r z t i _ := ⟨hf,hh.1,hh.2.1,hh.2.2⟩
      simp only [ite_eq_right hi,add_zero]
      exact fit.bill
  choose B hB hd hp using aux
  refine ⟨B,hB,fun j k x hj hk => (hd j x hj).symm.trans (hd k x hk),?_⟩
  have h := sum_le_sum (s := univ) (fun i _ => hp i)
  simpa [sum_add_distrib,← sum_filter,mul_comm] using h

theorem bill [Nonempty I] {m : Route s → ℕ} (hm : (P.road b σ s).Spanning m)
    (J : Finset I) (fix : ∀ i, i ∉ J → σ i = i) :
    ∃ z, Fintype.card (City s) + (∑ i, price (P.pattern b z i))
      ≤ (∑ e, m e) + 2 + 40 * J.card := by
  have hp (a) : Bundle.shadow (oddPart m) a ≤ 1 := by
    cases a <;> exact oddPart_le m _
  obtain ⟨r,z,t,heq⟩ := as_bits _ hp
  have ha := Bundle.parity hm.odd_even (oddPart_le m)
  have he (v) : Even ((P.core b σ).deg (read r z t) v) := by
    rw [← heq,core,← Bundle.core_shadow _ _ ha]
    exact hm.odd_even _
  obtain ⟨B,hB,hd,hcost⟩ := find_regions J fix he
  rw [← heq] at hB
  have hc := Bundle.compress hm (fun x => (P.three b σ x).le) B hB hd
  have ht (a) : oddPart m (Bundle.entry a) = (t a).toNat :=
    congrFun heq (.inr a)
  rw [heq] at hc
  change Fintype.card (City s) + (∑ x, (P.core b σ).hole (read r z t) x) +
    (∑ a, if oddPart m (Bundle.entry a) = 0 then 2 else 0) +
    (∑ j, (P.core b σ).credit (read r z t) (B j)) ≤ (∑ e, m e) + 2 at hc
  simp only [ht,Fintype.sum_prod_type] at hc
  simp only [localCost,sum_add_distrib] at hcost
  refine ⟨z,?_⟩
  omega

end Network

namespace Layout
instance : NeZero steps := ⟨by decide⟩
instance : NeZero tails := ⟨by decide⟩
set_option synthInstance.maxSize 512
variable {n d K : ℕ} (A : Layout n d K)
variable {s : Tie (Place steps n) → Strip} {σ : Equiv.Perm (Place steps n)}

theorem expanded [NeZero n] (v : Word n) (J : Finset (Place steps n))
    (fix : ∀ i, i ∉ J → σ i = i) (hj : J.card ≤ n)
    {m : Route s → ℕ} (hm : (A.net.road (A.net.no v) σ s).Spanning m) :
    Fintype.card (City s) + target*n < (∑ e, m e) + 2 + 40*n := by
  obtain ⟨z,hz⟩ := Network.bill hm J fix
  have hh := A.row_lower v z
  unfold Network.rowCost at hh
  omega

end Layout
end Hamilton
