module

public import Lemmata.TspBounds.Weighted.Tours
public import Lemmata.TspBounds.Common.Ball
public import Lemmata.BoundedIndependence.FixedHost.Local.Additive

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! All possible physical edges lie in the union of the two constant
twist graphs. Each edge reads only the switch containing its initial
vertex (also when traversed backwards). -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
open FixedHost.Rank.Local (Reads Budget)
variable {k n : ℕ} {w : Wiring (k+1) n}

def unionRoad (w : Wiring (k+1) n) :=
  (physical w (fun _ => false)).join (physical w (fun _ => true))

def keys (w : Wiring (k+1) n) (x : City (k+1) n) (r : ℕ) :=
  ((unionRoad w).ball x r).image fun v => v.1.2

def arity : ℕ := (2*8+1)^radius

lemma union_degree (w : Wiring (k+1) n) (x) : (unionRoad w).deg (fun _ => 1) x ≤ 8 := by
  rw [unionRoad,deg_join]
  exact Nat.add_le_add (maximum w _ x) (maximum w _ x)

lemma lookup_card (w : Wiring (k+1) n) (x) : #(keys w x radius) ≤ arity :=
  card_image_le.trans (ball_bound (union_degree w) x radius)

lemma same_step {s t : Twists (k+1) n} {a b d} (he : (physical w s).links fare a b d)
    (ht : s a.1.2 = t a.1.2) : (physical w t).links fare a b d := by
  obtain ⟨e,he,rfl⟩ := he
  refine ⟨e,?_,rfl⟩
  rcases e with ⟨i,r⟩|e
  · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> change s i.2 = t i.2 at ht <;>
      simp only [Touches,physical,join,Sum.elim_inl,change,Function.comp_apply,cycle6,
        id_eq,turn,Equiv.coe_fn_mk,lift,ht] <;> tauto
  · exact he

lemma contained (w : Wiring (k+1) n) (t : Twists (k+1) n) :
    ∀ a b d, (physical w t).links fare a b d → b ∈ (unionRoad w).near a := by
  intro a b d h
  obtain ⟨e,he,_⟩ := same_step (t := fun _ => t a.1.2) h rfl
  cases ht : t a.1.2
  · rw [ht] at he
    exact near_of_touches (e := .inl e) he
  · rw [ht] at he
    exact near_of_touches (e := .inr e) he

variable [NeZero n] {y : Clean w} {C : Tour (City (k+1) n)}

lemma leg_local (hw : Connected w) (C : Tour (City (k+1) n)) (x : City (k+1) n) (r : ℕ)
    (h : ∀ t, dist w t x (C.visit x) ≤ r) :
    Reads (keys w x r) (fun t => dist w t x (C.visit x)) := by
  have cmp (s t : Twists (k+1) n) (he : ∀ i ∈ keys w x r, s i = t i) :
      dist w t x (C.visit x) ≤ dist w s x (C.visit x) := by
    refine nearby_distance (r := r) (H := unionRoad w) (x := x) (y := C.visit x)
      (routes hw s) (routes hw t) (contained w s) ?_ (h s)
    intro a ha _ _ hh
    apply same_step hh
    exact he _ (mem_image.mpr ⟨a,ha,rfl⟩)
  exact fun s t he => le_antisymm (cmp t s (fun i hi => (he i hi).symm)) (cmp s t he)

lemma tour_budget (hw : Connected w) (h : Selected y C) :
    Budget arity (Fintype.card (City (k+1) n) * (radius:ℝ))
      (fun t => C.cost (dist w t)) := by
  have he (x) : Budget arity (radius:ℝ) (fun t => dist w t x (C.visit x)) := by
    refine Budget.one (leg_local hw C x radius (fun t => h.short t x)) (lookup_card w x) (by positivity) ?_
    intro s t
    exact (h.short t x).trans (le_add_of_nonneg_left ((routes hw s).bounds
      (attained (routes hw s) x (C.visit x))).1)
  have := Budget.add univ (fun x t => dist w t x (C.visit x)) (fun _ => (radius:ℝ))
    (fun x _ => he x)
  simpa only [Tour.cost,sum_const,card_univ,nsmul_eq_mul] using this

end TspWeighted
