module

public import Lemmata.TspBounds.GraphGap
public import Lemmata.TspBounds.Complexity

/-!
# Uniform lower bounds under pairwise repricing

Bound the NO cost from below by the cost clipped at two. Bound the YES
cost from above by the full cost. Crucially, a selected column must also be
local when evaluated at *other* inputs. Composing each observed distance
with a fixed function of that distance preserves its scope and upper bound.
-/

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence FixedHost FixedHost.Rank FixedHost.Rank.Graphic
open Finset

namespace Rule
variable {I V X Y : Type} [Fintype V] {G : Cube I → SimpleGraph V}
  {φ : X → Cube I} {ψ : Y → Cube I} {α : ℝ} {k : ℕ}

private lemma mono (C : Circuit V) {D E : Distance V} (h : ∀ i j, D i j ≤ E i j) :
    twice D C ≤ twice E C :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j) (Nat.cast_nonneg _)

/-- The factor, observation budget and edge bound are independent of the rule. -/
theorem gap [DecidableEq I] (R : Rule V) (h : Family G φ ψ 5 k 11 α beta gamma)
    (ha : 1 ≤ α) : Gap (R.dist ∘ G) φ ψ (budget 5 k (2*11)) α beta gamma (2*11) := by
  have range (z : Cube I) (i j : V) :
      metric true (G z) i j ≤ R.dist (G z) i j ∧ R.dist (G z) i j ≤ metric false (G z) i j :=
    R.range i j _ (Nat.cast_nonneg _)
  refine ⟨ha,Graphic.positive,by norm_num,?_,?_⟩
  · intro x C
    exact ((h.gap true (by decide) ha Graphic.positive).no x C).trans
      (mono C fun i j => (range _ i j).1)
  · intro y
    obtain ⟨C,hC,hcost⟩ := (h.gap false (by decide) ha Graphic.positive).yes y
    refine ⟨C,?_,(mono C (fun i j => (range (ψ y) i j).2)).trans hcost⟩
    intro i j hij
    obtain ⟨hb,U,hU,hr⟩ := hC i j hij
    refine ⟨fun z => ⟨?_,?_⟩,U,hU,fun z w he => congrArg (R.price i j) (hr z w he)⟩
    · exact le_trans (by simp [metric]) (range z i j).1
    · simpa only [Function.comp_apply,Nat.cast_ofNat] using ((range z i j).2.trans (hb z).2)

private def pull {W : Type} (R : Rule V) (e : W ≃ V) : Rule W where
  price i j := R.price (e i) (e j)
  symm i j := R.symm (e i) (e j)
  range i j := R.range (e i) (e j)

private theorem uniform {H : Type} [Group H] [Fintype H] [DecidableEq H]
    {l g : ℕ} (A : Paired.Alphabet H g) (hl : l = Paired.Layered.steps)
    (hg : 100000000 ≤ g) : RobustBound := by
  let B := Fintype.card H
  let M := Paired.Layered.scale H l
  have hB : 0 < B := Fintype.card_pos
  have hl' : 0 < l := by rw [hl]; decide
  have hM : 0 < M := by unfold M Paired.Layered.scale Paired.Layered.width; positivity
  obtain ⟨c,hc,N₀,h₀⟩ := Graphic.exponential (budget 5 (2*l) (2*11)) Graphic.separation
    (by norm_num : (0:ℝ) < 2*11) (Concrete.fraction_pos hB hM)
  refine ⟨c,hc,max 3 (max N₀ (Concrete.limit B M)),?_⟩
  intro N reg hN hz
  obtain ⟨h3,hn⟩ := max_le_iff.mp hN
  obtain ⟨hN,hT⟩ := max_le_iff.mp hn
  obtain ⟨n,u,d,he,hn,hu,hz',hd,hκ⟩ := Concrete.sizes hB hM hT hz
  obtain ⟨ω,a,W,inst,G,hw,hω,h4,hg',hf⟩ := GraphGap.layout A hl hg hn hu hz' he hd
  let e := (Fintype.equivFinOfCardEq hw).symm
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have within (z) := (hg' z).pull e
  refine ⟨(host G).comap e,h4.pull e,⟨⟨_,within a⟩⟩,?_⟩
  intro Q hQ R
  apply of_circuits h3
  · intro G i j
    unfold dist
    rw [R.symm,SimpleGraph.dist_comm]
  intro α ha hb E T _ _ _
  let φ := Rank.translate (Paired.Layered.system ω) a
  let f := fun x => (⟨(G (φ x)).comap e,hQ _ (within _)⟩ : Subtype Q)
  let S := R.pull e.symm
  have eq (x) (i j : Fin N) : R.dist (f x).val i j = S.dist (G (φ x)) (e i) (e j) := by
    simp only [f,S,dist,pull,e.symm_apply_apply,relabel_dist e (hg' _).connected]
  rw [← hw] at hN hκ
  obtain ⟨lp,sdp⟩ := h₀ _ W _ _ E T α d _ φ _ hN hκ (translate_uniform hω a)
    (evaluate_uniform hω) (S.gap (hf _ hb) ha)
  rw [hw] at lp sdp
  exact ⟨fun F => lp (F.relabel e f eq), fun F => sdp (F.relabel e f eq)⟩

theorem robust : RobustBound := by
  classical
  exact uniform (Paired.Ball.alphabet 100000000) rfl le_rfl

theorem metric_cases (h : RobustBound) : GraphicBound := by
  obtain ⟨c,hc,N₀,h⟩ := h
  refine ⟨c,hc,N₀,?_⟩
  intro N reg hn hz
  obtain ⟨B,h4,hw,hB⟩ := h N reg hn hz
  specialize hB (Within B reg) (fun _ h => h)
  refine ⟨B,h4,hw,hB ⟨fun _ _ x => x,fun _ _ _ => rfl,fun _ _ _ _ =>
    ⟨min_le_right _ _,le_rfl⟩⟩,?_⟩
  intro t ht
  exact hB ⟨fun _ _ x => min t x,fun _ _ _ => rfl,fun _ _ _ _ =>
    ⟨min_le_min ht le_rfl,min_le_right _ _⟩⟩

end Rule
end Lemmata.TspBounds
