module

public import Lemmata.TspBounds.Intervals.Far

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-!
Use the paired construction of Pelleriti and Pokutta unchanged, with the
interval count in place of its independent-set count. We increase the fixed
girth parameter to reduce the cost of joining the selected cycles.
-/

noncomputable section
namespace Intervals
open FixedHost FixedHost.Rank FixedHost.Rank.Paired
open FixedHost.Rank.Paired.Layered
open Real (exp)

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {l n N d p g : ℕ}
    (A : Alphabet H g)

theorem layered (ω : Draws H l n) (hl : l = steps) (hn : 0 < n) (hg : 2 ≤ g) :
    ∃ b, ∀ w, 215886 * (Fintype.card H*n) < (plan A ω hg).G.score (plan A ω hg).O b w := by
  let P := plan A ω hg
  have hp : Lines (U := Fibre H n) P := ⟨fun _ => rfl, fun _ => rfl⟩
  have hu : 0 < Fintype.card H * n := Nat.mul_pos Fintype.card_pos hn
  have hr := rows_card H n hl
  have he := tiles_card H n hl
  apply hp.missing
  · change _ ≤ _ + Fintype.card (Tile H l n)
    omega
  · change _ < 2 ^ Fintype.card (Row H l n) *
        (41^(Fintype.card (Row H l n) + Fintype.card (Tile H l n) - _) * 6^_)
    rw [hr, he, show Fintype.card (Fibre H n) = Fintype.card H*n by simp [Fibre],
      show 10000*(100*(Fintype.card H*n)) = 1000000*(Fintype.card H*n) by omega, hl, Layered.steps]
    exact separation hu

namespace Binary
open FixedHost.Rank.Local

abbrev factor : ℝ := 1.008994
abbrev high : ℝ := 1.0000007
abbrev low : ℝ := 1.0000006

lemma lower {N u p : ℕ} (hN : N = 12000000*u+p) (hp : p ≤ u)
    {α : ℝ} (ha : α ≤ factor) : 2*N*α*high ≤ (2*N+↑(215886*u):ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℝ)*N))
    (by norm_num [high])) ?_
  rw [hN]
  unfold factor high
  push_cast
  linarith [show (p:ℝ) ≤ u by exact_mod_cast hp, Nat.cast_nonneg (α := ℝ) u]

lemma upper {N u p n a : ℕ} (hN : N = 12000000*u+p) (hp : p ≤ u)
    (ha : a ≤ 3*u) (hn : 100000000*n ≤ 2*(1500000*u) + 100000000*(2*a)) :
    2*(N+n+p:ℝ) ≤ 2*N*low := by
  have hh : 10000000*(N+n+p) ≤ 10000006*N := by omega
  have he : (10000000:ℝ)*(N+n+p) ≤ 10000006*N := by exact_mod_cast hh
  unfold low
  linarith

include A in
theorem family (hl : l = steps) (hg' : g = 100000000) (hN : N = 12000000*(Fintype.card H*n)+p)
    (hn : 0 < n) (hp : 0 < p) (hpu : p ≤ Fintype.card H*n)
    (hd : scale H l*d ≤ n) {α : ℝ} (ha : 1 ≤ α) (ha' : α ≤ factor) :
    ∃ (ω : Draws H l n) (b : Cube (Layered.Row H l n))
      (D : Cube (Layered.Row H l n) → Pricing (Fin N)),
      IndependentTo (system ω) (2*d) ∧ (∀ x, Bounded 4 (D x)) ∧
      TourGap D (translate (system ω) b) (evaluate (system ω)) (2*(2*l)) α high low := by
  obtain ⟨ω,hω⟩ := supply (H := H) (l := l) (by rw [hl]; decide) hn hd
  have hg : 2 ≤ g := by omega
  let P := plan A ω hg
  have hheads : P.O.heads.card ≤ 3*(Fintype.card H*n) := heads
  have htiles := tiles_card H n hl
  obtain ⟨b,hb⟩ := layered A ω hl hn hg
  have hc : Fintype.card (Town (Tile H l n) p) = N := by
    rw [Town.total, htiles, hN]
    ring
  have hu := Nat.mul_pos (Fintype.card_pos (α := H)) hn
  obtain ⟨D,hD,hgap⟩ := P.gap hp (by omega) hc (lift A ω hg) (labels A ω)
    (signals A ω hg) (reads A ω)
    (S := system ω) (fun y => ⟨word y,encoded A ω hg y⟩)
    hb ha (β := high) (by norm_num [high]) (lower hN hpu ha') (γ := low)
    (fun z hz => by rw [htiles,hg'] at hz; exact upper hN hpu hheads hz)
  exact ⟨ω,b,D,hω,hD,hgap⟩

def Bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
      1 ≤ α → α ≤ 1.008994 →
        (LPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R) ∧
        (SDPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R)

include A in
theorem with_lift (hl : l = steps) (hg : g = 100000000) : Bound := by
  let B := Fintype.card H
  let M := scale H l
  have hB : 0 < B := Fintype.card_pos
  have hp : 0 < l := by rw [hl]; decide
  have hM : 0 < M := by unfold M Layered.scale Layered.width; positivity
  have hgap : low < high := by norm_num [low, high]
  obtain ⟨c,hc,N₀,h₀⟩ := local_exponential_on (k := 2*(2*l)) hgap (fraction_pos hB hM)
  refine ⟨c,hc,max N₀ (threshold B M),?_⟩
  intro N hN E R _ _ _ α ha ha'
  obtain ⟨hN,hT⟩ := max_le_iff.mp hN
  obtain ⟨n,p,d,he,hn,hp',hpu,hd,hκ⟩ := sizes hB hM hT
  obtain ⟨ω,b,D,hω,hD,hG⟩ := family A hl hg he hn hp' hpu hd ha ha'
  exact h₀ N hN _ _ _ _ _ d hκ (translate_uniform hω b) (evaluate_uniform hω)
    D α hG (Bounded 4) (fun _ => hD _) E R

theorem sparse_exponential :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ 1.008994 →
          (LPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R) ∧
          (SDPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R) :=
  with_lift (Ball.alphabet 100000000) rfl rfl

end Binary
end Intervals
