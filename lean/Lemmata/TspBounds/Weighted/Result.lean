module

public import Lemmata.TspBounds.Weighted.Thresholds
public import Lemmata.TspBounds.Weighted.Layout

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A common finite family of integer metrics and selected tours. The
guarantee is required on all feasible points, and the same points must
recover the costs of these tours simultaneously on all inputs. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank
open Real (exp)
variable {N k n d K q : ℕ} {w : Wiring (k+1) n}

def General (N : ℕ) (c : ℝ) : Prop :=
  ∃ (W X Y : Type) (_ : Fintype W) (_ : Fintype X) (_ : Fintype Y)
      (_ : Nonempty X) (_ : Nonempty Y)
      (D : X → W → W → ℝ) (T : Y → Tour W),
    Fintype.card W = N ∧ (∀ x, TspCount.Metric (D x)) ∧
    (∀ x u v, ∃ a : ℕ, D x u v = a) ∧
    ∀ α : ℝ, 1 ≤ α → α ≤ 1.022088 → Lower D T α (exp (c*N))

lemma padded_integer [NeZero n] (hw : Connected w) (v : City (k+1) n)
    (t : Twists (k+1) n) (x y : Pad.More (City (k+1) n) q) :
    ∃ a : ℕ, padded q w v t x y = a := by
  obtain ⟨a,ha⟩ := Road.integral (Road.attained (routes hw t) (Pad.project v x) (Pad.project v y))
  have fee (z : Pad.More (City (k+1) n) q) : ∃ b : ℕ, Pad.fee z = b := by
    cases z
    · exact ⟨0,by simp [Pad.fee]⟩
    · exact ⟨1,by simp [Pad.fee]⟩
  obtain ⟨b,hb⟩ := fee x
  obtain ⟨j,hj⟩ := fee y
  unfold padded Pad.extend dist
  rw [ha,hb,hj]
  split
  · exact ⟨a,by simp⟩
  · exact ⟨a+(b+j),by push_cast; rfl⟩

def Sufficient (N d : ℕ) (c u δ : ℝ) := arity ≤ d ∧
  ∀ r : ℕ, δ * exp (speed u*d) ≤ 54*(r+1:ℝ)^2 → exp (c*N) ≤ r

variable {c u δ : ℝ}

lemma from_distributions [NeZero n] (hk : k+1 = blocks) (hw : Connected w)
    (hs : TspCount.small (label w) K ≤ allowance (6*blocks) K) (a : Scale n K q)
    (hN : 108*blocks*n+q = N)
    (φ : Cube (Name n) → Twists (k+1) n) (hn : Nonempty (Clean w))
    (hφ : UniformTo φ (2*d)) (hψ : UniformTo (fun y : Clean w => twist y.val) (2*d))
    (hh : ∀ x, expensive w (φ x)) (hu : 0 < u) (hg : γ + arity*u + δ ≤ β)
    (hr : Sufficient N d c u δ) : General N c := by
  let v : City (k+1) n := Classical.arbitrary _
  choose T hB hM hy using padded_yes hk hw v hs a
  let D := padded q w v
  have hp : 0 < scaleCost n := by have := NeZero.pos n; unfold scaleCost; positivity
  have sep : Separation D T φ (fun y : Clean w => twist y.val) arity (scaleCost n) 1.022088 β γ :=
    ⟨hp,by norm_num [β],hB,hM,fun x => padded_no hk hw v (hh x),hy⟩
  refine ⟨Pad.More (City (k+1) n) q,Twists (k+1) n,Clean w,inferInstance,inferInstance,
    inferInstance,⟨fun _ => false⟩,hn,D,T,?_,padded_metric hw v,padded_integer hw v,?_⟩
  · rw [Fintype.card_sum,city_card,Fintype.card_fin,hk,hN]
  · intro α hα hα'
    exact sep.lower hφ hψ hu hr.1 hg hr.2 hα hα'

theorem from_layout [NeZero n] (A : Layout n d K) (a : Scale n K q) (hN : 108*blocks*n+q = N)
    (hu : 0 < u) (hg : γ + arity*u + δ ≤ β) (hr : Sufficient N d c u δ) : General N c :=
  from_distributions (k := 999999) rfl A.joined A.sparse a hN (translate A.S A.t)
    A.clean A.no A.yes A.hard hu hg hr

end TspWeighted
