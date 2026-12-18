module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Gap
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Choose a shuffling and a far translate for a prescribed size. The
group and the number of layers are held fixed throughout each family.
-/
namespace Layered

abbrev steps : ℕ := 500000
abbrev scale (H : Type) [Fintype H] (l : ℕ) := 1024*(width H l)^2

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {l n N d p g : ℕ}
    (A : Alphabet H g)

lemma rows_card (H : Type) [Fintype H] (n : ℕ) (hl : l = steps) :
    Fintype.card (Row H l n) = 10000*(100*(Fintype.card H*n)) := by
  simp only [Row,Layer,Slice,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [hl,steps]
  ring

lemma tiles_card (H : Type) [Fintype H] (n : ℕ) (hl : l = steps) :
    Fintype.card (Tile H l n) = 1500000*(Fintype.card H*n) := by
  simp only [Tile,Var,Fibre,Color,Fintype.card_prod,Fintype.card_fin]
  rw [hl,steps]
  ring

include A in
theorem family (hl : l = steps) (hg' : g = 100000) (hN : N = 12000000*(Fintype.card H*n)+p)
    (hn : 0 < n) (hp : 0 < p) (hpu : p ≤ Fintype.card H*n)
    (hd : scale H l*d ≤ n) {α : ℝ} (ha : 1 ≤ α) (ha' : α ≤ α₄) :
    ∃ (ω : Draws H l n) (b : Cube (Row H l n))
      (D : Cube (Row H l n) → Pricing (Fin N)),
      IndependentTo (system ω) (2*d) ∧ (∀ x, Bounded 4 (D x)) ∧
      Local.TourGap D (translate (system ω) b) (evaluate (system ω)) (2*(2*l)) α β₄ γ₄ := by
  let u := Fintype.card H*n
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨ω,hω⟩ := supply (H := H) (l := l) (by rw [hl]; decide) hn hd
  have hg : 2 ≤ g := by omega
  let P := plan A ω hg
  have hheads : P.O.heads.card ≤ 3*u := heads
  have htiles := tiles_card H n hl
  have hr : Fintype.card (Tile H l n) = 15000*(100*u) := by
    rw [htiles]; unfold u; ring
  obtain ⟨b,hb⟩ := P.G.missing P.O (n := 100*u) (by omega)
    (by omega) (rows_card H n hl) hr
  have hc : Fintype.card (Town (Tile H l n) p) = N := by
    rw [Town.total,htiles,hN]
    ring
  have hn' : 3 ≤ N := by unfold u at hu; omega
  obtain ⟨D,hD,hgap⟩ := P.gap hp hn' hc (lift A ω hg) (labels A ω)
    (signals A ω hg) (reads A ω)
    (S := system ω) (fun y => ⟨word y,encoded A ω hg y⟩)
    hb ha (β := β₄) (by norm_num [β₄]) (lower_prices hN hpu ha') (γ := γ₄)
    (fun z hz => by rw [htiles,hg'] at hz; exact upper_prices hN hpu hheads hz)
  exact ⟨ω,b,D,hω,hD,hgap⟩

end Layered

end FixedHost.Rank.Paired
