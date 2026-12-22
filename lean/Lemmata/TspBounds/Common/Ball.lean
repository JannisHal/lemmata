module

public import Lemmata.TspBounds.Common.EdgeColors
public import Lemmata.TspBounds.Common.Weighted

@[expose] public section

namespace Lemmata.TspBounds

/-! Locality of short paths in a fixed bounded-degree union of roads.
The hypotheses transfer an individual edge with its full length. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E F : Type} [Fintype F] [DecidableEq V]
variable {H : Road V F} {G G' : Road V E} {w : E → ℕ} {d r : ℕ} {x y : V}

def near (H : Road V F) (x : V) :=
  insert x (((H.incident x).image H.src) ∪ ((H.incident x).image H.dst))

def ball (H : Road V F) (x : V) : ℕ → Finset V
  | 0 => {x}
  | r+1 => (H.ball x r).biUnion H.near

lemma near_bound (h : ∀ v, H.deg (fun _ => 1) v ≤ d) (x) : #(H.near x) ≤ 2*d+1 := by
  have hh := (H.incident_bound x).trans (h x)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    ((Nat.add_le_add (card_image_le.trans hh) (card_image_le.trans hh)).trans_eq
      (two_mul d).symm)) 1)

lemma ball_bound (h : ∀ v, H.deg (fun _ => 1) v ≤ d) (x r) : #(H.ball x r) ≤ (2*d+1)^r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball,pow_succ]
    refine card_biUnion_le.trans ((sum_le_sum (fun v _ => near_bound h v)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ih

lemma near_of_touches {e} (he : H.Touches e x y) : y ∈ H.near x := by
  apply mem_insert_of_mem
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,.inl ha⟩,hb⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,.inr hb⟩,ha⟩)

lemma ball_mono (H : Road V F) (x) : Monotone (H.ball x) := by
  apply monotone_nat_of_le_succ
  intro r y hy
  rw [ball]
  exact mem_biUnion.mpr ⟨y,hy,mem_insert_self _ _⟩

lemma copy_path (h : Routes (G.links w))
    (sub : ∀ a b t, G.links w a b t → b ∈ H.near a)
    (keep : ∀ a ∈ H.ball x r, ∀ b t, G.links w a b t → G'.links w a b t)
    {a b : V} {t : ℝ} (p : Path (G.links w) a b t) {s : ℕ} (hs : a ∈ H.ball x s)
    (ht : s + t ≤ r) :
    Path (G'.links w) a b t ∧ ∃ u : ℕ, b ∈ H.ball x u ∧ (u:ℝ) ≤ s + t := by
  induction p generalizing s with
  | nil => exact ⟨.nil _,s,hs,by simp⟩
  | @edge a b t he =>
    have hu := h.unit he
    have hr : s ≤ r := by exact_mod_cast (show (s:ℝ) ≤ r by linarith)
    refine ⟨.edge (keep a (H.ball_mono x hr hs) b t he),s+1,?_,by push_cast; linarith⟩
    rw [ball]
    exact mem_biUnion.mpr ⟨a,hs,sub a b t he⟩
  | @append a b c u v p q ih jh =>
    have hv := (h.bounds q).1
    obtain ⟨hp,i,hi,hu⟩ := ih hs (by linarith)
    obtain ⟨hq,j,hj,hw⟩ := jh hi (by linarith)
    exact ⟨.append hp hq,j,hj,by linarith⟩

lemma nearby_distance (h : Routes (G.links w)) (h' : Routes (G'.links w))
    (sub : ∀ a b t, G.links w a b t → b ∈ H.near a)
    (keep : ∀ a ∈ H.ball x r, ∀ b t, G.links w a b t → G'.links w a b t)
    (ht : G.distance w x y ≤ r) : G'.distance w x y ≤ G.distance w x y := by
  have hs : x ∈ H.ball x 0 := by simp [ball]
  exact h'.upper (copy_path h sub keep (attained h x y) hs (by simpa using ht)).1

end TspCount.Road
