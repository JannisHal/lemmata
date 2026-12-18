module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Transfer

/-! Independence reduces to two bounded-distance decoding calls, even for
sets taking both elements in some positions and neither element in others. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Bases
variable {X : Type} {m d : ℕ} {u : X → Cube m}

def guess (I : Finset (Ground m)) (b : Bool) : Cube m := fun i =>
  if b then decide ((i,true) ∈ I) else !decide ((i,false) ∈ I)

lemma guess_sum (I : Finset (Ground m)) (z : Cube m) :
    dist (guess I true) z + dist (guess I false) z + 2*((I ∩ graph z).card:ℝ) = m + (I.card:ℝ) := by
  let w := fun i b => val (decide ((i,b) ∈ I))
  have he : (I.card:ℝ) = ∑ i : Fin m, (w i true + w i false) := by
    have H : (∑ e : Ground m, val (decide (e ∈ I))) = (I.card:ℝ) := by simp [val]
    rw [← H,Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => by rw [Fintype.sum_bool]
  have hz : ((I ∩ graph z).card:ℝ) = ∑ i : Fin m, w i (z i) := by
    have hg : I ∩ graph z = (graph z).filter (· ∈ I) := by ext; simp [and_comm]
    rw [hg,graph,filter_map,card_map]
    change ((univ.filter fun i => (i,z i) ∈ I).card:ℝ) = _
    simp [w,val]
  rw [dist,dist,he,hz,mul_sum,show (m:ℝ) = ∑ _ : Fin m, (1:ℝ) by simp]
  simp only [← sum_add_distrib]; apply sum_congr rfl; intro i _
  by_cases h₁ : (i,true) ∈ I <;> by_cases h₂ : (i,false) ∈ I <;> cases z i <;>
    norm_num [guess,w,val,h₁,h₂]

lemma find_center (I : Finset (Ground m)) (z : Cube m) (hi : I.card ≤ m)
    (hz : m-d < (I ∩ graph z).card) : ∃ b, dist (guess I b) z < d := by
  have hh : (m:ℝ) < d + ((I ∩ graph z).card:ℝ) := by exact_mod_cast (show m < d + (I ∩ graph z).card by omega)
  by_contra! h
  linarith only [h false,h true,guess_sum I z,hh,show (I.card:ℝ) ≤ m by exact_mod_cast hi]

/-- On words not within distance `< d`, the decoder can return anything.
Even the spurious candidates are checked against the actual input set. -/
theorem decode (dec : Cube m → Option X)
    (hc : ∀ i w, dist w (u i) < d → dec w = some i) (I : Finset (Ground m)) :
    Allowed (centers u) m d I ↔ I.card ≤ m ∧
      ∀ b : Bool, ∀ i : X, dec (guess I b) = some i → (I ∩ graph (u i)).card ≤ m-d := by
  constructor
  · exact fun h => ⟨h.1,fun _ i _ => h.2 i⟩
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun i => ?_⟩
    by_contra! hn
    obtain ⟨b,hb⟩ := find_center I (u i) hi hn
    exact hn.not_ge (h b i (hc i _ hb))
end LPPCP.Bases
