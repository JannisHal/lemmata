module

public import Lemmata.TspBounds.GraphStatement
public import Lemmata.TspBounds.Intervals.Lower
public import Lemmata.BoundedIndependence.FixedHost.Graphic.Instances

/-!
# A stronger soundness estimate on the published graphs

Keep the original `Core`, graph construction, cycle assembly and promise
proofs. Use the actual forced score, rather than its weaker consequence in
`Core.no`, when applying the two-copy decoder to a projected tour.
-/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.GraphGap
open Lemmata.BoundedIndependence FixedHost FixedHost.Rank FixedHost.Rank.Graphic
open Paired Finset

private lemma margin {N m a : ℕ} {regular : Bool} {α : ℝ}
    (h : Size N m regular) (ha : α ≤ graphicFactor regular)
    (hh : 2000000 * N + 431772 * m ≤ 1000000 * a) : 2*N*α*beta ≤ (a:ℝ) := by
  have p : (2000000:ℝ)*N + 431772*m ≤ 1000000*a := by exact_mod_cast hh
  have q : (1000:ℝ)*N ≤ (1000*(Graphic.scale regular:ℝ)+1)*m := by exact_mod_cast h.hi
  have step := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (show 0 ≤ (2:ℝ)*N by positivity)) Graphic.positive
  apply step.trans
  cases regular <;> norm_num [graphicFactor,beta,Graphic.scale] at q ⊢ <;>
    linarith [Nat.cast_nonneg (α := ℝ) m]

variable {J E X V : Type} [DecidableEq E] [DecidableEq J] [Fintype E] [Fintype J]

/-- The factor on the cheap side and all the graph promises come from the
existing certificate. The improvement on the expensive side survives both
stretching and relabeling, for every tour, not only the selected ones. -/
private theorem sharpen [Nonempty E] {F : Frame J E X} {D : Fill J}
    {σ : Cube J → Side E → Bool} {S : J → Finset V} {a : Cube J} {k u : ℕ}
    (hr : Single F.R) (hm : Fintype.card J = 1000000*u)
    (core : Core (fun z => F.net (σ z)) (translate S a) (evaluate S)
      (F.stretch D) k (Fintype.card J) D.regular)
    (hs : ∀ z, F.P.Signals z (σ z)) (hy : ∀ y, ∃ w, F.P.RealizesInput (evaluate S y) w)
    (hn : ∀ w, 215886*u < F.P.G.score F.P.O a w) :
    AtMostFour (host (F.graphs D σ)) ∧
    (∀ z, Within (host (F.graphs D σ)) D.regular (F.graphs D σ z)) ∧
    ∀ α ≤ graphicFactor D.regular, Family (F.graphs D σ) (translate S a) (evaluate S)
      5 k 11 α beta gamma := by
  obtain ⟨cert,h4,hw⟩ := Frame.expand (D := D) (σ := σ) hr core
  refine ⟨h4,hw,fun α ha => ⟨cert.scope,cert.connected,cert.bound,?_,?_⟩⟩
  · intro x C
    apply margin cert.size ha
    have : Nontrivial (Venue J E) := by
      obtain ⟨e⟩ := (inferInstance : Nonempty E)
      exact ⟨⟨Venue.node true e 0,Venue.node false e 0,by simp⟩⟩
    let z := translate S a x
    obtain ⟨B,hB,hc⟩ := Stretch.project (core.fits z) (retained (F.graphs D σ z) C)
    obtain ⟨w,hw⟩ := hy x
    have forced (v : Cube E) : 215886*u < F.P.G.score F.P.O z v := by
      unfold z Rank.translate
      rw [F.P.shifted hw]
      exact hn _
    have hd := Frame.two_scores hB (hs z) _ forced
    change _ ≤ 1000000*C.twiceCost (near (F.graphs D σ z))
    rw [Circuit.payment]
    omega
  · exact (cert.family (α := 1) (by cases D.regular <;> norm_num [Graphic.threshold])).yes

open Paired.Layered

/-- Instantiate the stronger decoder with the interval-count translate on
exactly the layout used to build the host. -/
theorem layout {H : Type} [Group H] [Fintype H] [DecidableEq H] {l n g d u N : ℕ}
    {regular : Bool} (A : Alphabet H g) (hl : l = Layered.steps) (hg : 100000000 ≤ g)
    (hn : 0 < n) (hu : u ≤ 5*(Fintype.card H*n)) (hz : regular = true → u%2 = 0)
    (hN : N = Graphic.scale regular * (1000000*(Fintype.card H*n)) + u)
    (hd : Layered.scale H l*d ≤ n) :
    ∃ (ω : Draws H l n) (a : Cube (Layered.Row H l n)) (W : Type) (_ : Fintype W)
      (G : Cube (Layered.Row H l n) → SimpleGraph W),
      Fintype.card W = N ∧ IndependentTo (system ω) (2*d) ∧
      AtMostFour (host G) ∧ (∀ z, Within (host G) regular (G z)) ∧
      ∀ α ≤ graphicFactor regular,
        Family G (translate (system ω) a) (evaluate (system ω)) 5 (2*l) 11 α beta gamma := by
  have hg' : 2 ≤ g := by omega
  have hj := rows_card H n hl
  have he := tiles_card H n hl
  have hpos := Nat.mul_pos (Fintype.card_pos (α := H)) hn
  have hj' : Nonempty (Layered.Row H l n) := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Tile H l n) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ω,hω⟩ := Layered.supply (H := H) (l := l) (by rw [hl]; decide) hn hd
  obtain ⟨a,ha⟩ := Intervals.layered A ω hl hn hg'
  have hi := Concrete.ideal A ω hg'
  obtain ⟨R,hR,hc⟩ := hi.join
  let F : Concrete.Place H l n := ⟨plan A ω hg',R⟩
  let D : Fill (Layered.Row H l n) := ⟨hj'.some,u,regular⟩
  have ratio : 2*Fintype.card (Tile H l n) = 3*Fintype.card (Layered.Row H l n) := by omega
  have few : 1000000*F.P.O.heads.card ≤ 3*Fintype.card (Layered.Row H l n) := by
    have hb : F.P.O.heads.card ≤ 3*(Fintype.card H*n) := Layered.heads
    omega
  have realize (y) : ∃ w, F.P.RealizesInput (evaluate (system ω) y) w :=
    ⟨word y, encoded A ω hg' y⟩
  have core := F.build D (Layered.lift A ω hg') hi hR hc hg few hj ratio hz
    (show 1000*u ≤ Fintype.card (Layered.Row H l n) by omega)
    (signals A ω hg') (reads A ω) (S := system ω) realize (a := a)
    (fun w => by have h : 215886*(Fintype.card H*n) < F.P.G.score F.P.O a w := ha w; omega)
  refine ⟨ω,a,(F.stretch D).City,inferInstance,F.graphs D (labels A ω),?_,hω,
    sharpen (D := D) (F := F) (σ := labels A ω) (u := Fintype.card H*n)
      hR (by omega) core (signals A ω hg') realize ha⟩
  rw [F.size D ratio,hj,hN]
  change Graphic.scale regular * _ + u = _
  congr 2
  omega

end Lemmata.TspBounds.GraphGap
