module

public import Lemmata.TspBounds.Hamilton.Geometry
public import Lemmata.TspBounds.Common.Paths

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Host shortest paths at all prices. Unit edges are those of G.
Every missing edge has price 1+2θ and distance three at full price. -/
noncomputable section
namespace Hamilton
open Finset TspCount SimpleGraph
variable {W : Type}

open scoped Classical in
def tariff (G : SimpleGraph W) (θ : ℝ) (x y : W) := if G.Adj x y then 1 else 1 + 2*θ

def links (H G : SimpleGraph W) (θ : ℝ) : Links W :=
  fun x y d => H.Adj x y ∧ d = tariff G θ x y

def priceDist (H G : SimpleGraph W) (θ : ℝ) := shortest (links H G θ)

structure Geometry (H G : SimpleGraph W) : Prop where
  sub : G ≤ H
  connected : G.Connected
  detour : ∀ {x y}, H.Adj x y → ¬ G.Adj x y → G.dist x y = 3

namespace Geometry
variable {H G : SimpleGraph W} {θ : ℝ} (g : Geometry H G) (hp : 0 < θ) (hu : θ ≤ 1)
include g

lemma routes (hp : 0 < θ) : Routes (links H G θ) := by
  constructor
  · exact path_of_graph g.connected fun _ _ h => ⟨_,g.sub h,rfl⟩
  · rintro x y _ ⟨h,rfl⟩
    refine ⟨h.symm,?_⟩
    by_cases hg : G.Adj x y
    · simp [tariff,hg,hg.symm]
    · have hng : ¬ G.Adj y x := fun e => hg e.symm
      simp [tariff,hg,hng]
  · rintro x y _ ⟨_,rfl⟩
    unfold tariff; split <;> linarith

lemma metric (hp : 0 < θ) : TspCount.Metric (priceDist H G θ) := (g.routes hp).metric

lemma host_connected : H.Connected := g.connected.mono g.sub

lemma interpolation {x y} (h : H.Adj x y) (θ : ℝ) :
    tariff G θ x y = (1-θ) * H.dist x y + θ * G.dist x y := by
  rw [dist_eq_one_iff_adj.mpr h]
  unfold tariff
  split
  next ha => rw [dist_eq_one_iff_adj.mpr ha]; push_cast; ring
  next ha => rw [g.detour h ha]; push_cast; ring

include hp hu in
lemma lower (x y : W) :
    (1-θ) * H.dist x y + θ * G.dist x y ≤ priceDist H G θ x y := by
  let D := fun x y => (1-θ) * H.dist x y + θ * G.dist x y
  have tr (x y z) : D x z ≤ D x y + D y z := by
    have hh : (H.dist x z:ℝ) ≤ H.dist x y + (H.dist y z:ℝ) := by
      exact_mod_cast g.host_connected.dist_triangle
    have hg : (G.dist x z:ℝ) ≤ G.dist x y + (G.dist y z:ℝ) := by
      exact_mod_cast g.connected.dist_triangle
    unfold D
    linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hg hp.le]
  exact (g.routes hp).dominate D (by simp [D]) tr
    (fun _ _ _ h => le_of_eq ((g.interpolation h.1 θ).symm.trans h.2.symm)) x y

include hp hu in
lemma on_edge {x y} (h : H.Adj x y) :
    priceDist H G θ x y = tariff G θ x y := by
  exact le_antisymm ((g.routes hp).upper (.edge ⟨h,rfl⟩)) (by
    rw [g.interpolation h]; exact g.lower hp hu x y)

lemma upper (hp : 0 < θ) (x y : W) : priceDist H G θ x y ≤ G.dist x y := by
  obtain ⟨p,hp'⟩ := g.connected.exists_walk_length_eq_dist x y
  rw [← hp']
  clear hp'
  induction p with
  | nil => simp [(g.metric hp).self]
  | @cons x y z h p ih =>
    have he : priceDist H G θ x y ≤ 1 :=
      (g.routes hp).upper (.edge ⟨g.sub h,(ite_eq_left h).symm⟩)
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact ((g.metric hp).triangle x y z).trans (add_le_add he ih)

lemma full (x y) : priceDist H G 1 x y = G.dist x y := by
  apply le_antisymm (g.upper zero_lt_one _ _)
  simpa using g.lower zero_lt_one le_rfl x y

include hp hu in
lemma tour_lower [Fintype W] [Nontrivial W] (T : Tour W) :
    (1-θ) * Fintype.card W + θ * (∑ x, G.dist x (T.visit x) : ℕ) ≤
      T.cost (priceDist H G θ) := by
  have hh : (Fintype.card W:ℝ) ≤ ∑ x, (H.dist x (T.visit x) : ℝ) := calc
    _ = ∑ _x : W, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun x _ => by exact_mod_cast g.host_connected.pos_dist_of_ne (T.ne x).symm
  have ha := sum_le_sum (s := univ) (fun x _ => g.lower hp hu x (T.visit x))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ha
  rw [Nat.cast_sum]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)) le_rfl) ha

end Geometry

namespace Network
open FixedHost.Rank (Cube)
variable {I V : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [Nonempty I]
variable {P : Network I V} {s : Tie I → Strip} {u : Cube V} {J : Finset I}

lemma geometry (h : (P.before u s).Marks (P.factor u s) (tip s) J) (b : Cube I) :
    Geometry (P.host (spliceAt J) s) (P.graph b (spliceAt J) s) :=
  ⟨P.sub _ _ _,(robust h b).connected,fun hh ha => stretch hh ha⟩

end Network
end Hamilton
