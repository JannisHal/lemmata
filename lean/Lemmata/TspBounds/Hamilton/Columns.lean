module

public import Lemmata.TspBounds.Hamilton.Pricing
public import Lemmata.TspBounds.Hamilton.Joint

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Exact costs in physical labels. Each disagreeing row changes two
unit attachments, giving a surcharge of four times the discount. -/
noncomputable section
namespace Hamilton.Network
open Finset TspCount TspCount.Road
open FixedHost.Rank (Cube bitCost gap)
variable {I V : Type} (P : Network I V) (b c : Cube I) (σ : Equiv.Perm I) (s : Tie I → Strip)

def delta (θ : ℝ) : Route s → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (Sum.elim
    (fun h => if loose h.2 then 2 * θ * bitCost (b h.1) (c h.1) else 0)
    (fun _ => 0)) (fun _ => 0))

lemma fixed_delta (θ : ℝ) (e : Route s) (h : ¬ movedAt b c s e) :
    delta b c s θ e = 0 := by
  rcases e with e|((⟨i,a⟩|a)|e) <;> try rfl
  by_cases ha : loose a
  · have hh : b i = c i := by_contra fun hn => h ⟨i,a,ha,hn,rfl⟩
    simp [delta,hh,FixedHost.Rank.bitCost]
  · simp [delta,ha]

lemma edge_delta {θ : ℝ} (g : Geometry (P.host σ s) (P.graph b σ s)) (hp : 0 < θ) (hu : θ ≤ 1)
    (e : Route s) :
    priceDist (P.host σ s) (P.graph b σ s) θ
        ((P.physical c σ s).src e) ((P.physical c σ s).dst e) = 1 + delta b c s θ e := by
  have hh := P.sub c σ s (P.edge c σ s e)
  rw [g.on_edge hp hu hh]
  by_cases h : movedAt b c s e
  · obtain ⟨i,a,ha,hb,rfl⟩ := h
    rw [g.interpolation hh,SimpleGraph.dist_eq_one_iff_adj.mpr hh,P.detour b c σ s i a ha hb]
    simp only [delta,Bundle.entry,Sum.elim_inr,Sum.elim_inl,ite_eq_left ha,bitCost,ite_eq_right hb]
    push_cast; ring
  · rw [fixed_delta b c s θ e h,add_zero]
    exact ite_eq_left (P.unchanged b c σ s e h)

variable [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] in
lemma sum_delta (θ : ℝ) : (∑ e, delta b c s θ e) =
    4*θ*(Fintype.card I:ℝ)*gap 0 b c := by
  have hl (i : I) : ∑ a : Fin 6, (if loose a then 2 * θ * bitCost (b i) (c i) else 0) =
      4*θ*bitCost (b i) (c i) := by
    simp only [Fin.sum_univ_succ]
    simp [loose]; ring
  simp only [delta,Fintype.sum_sum_type,Sum.elim_inr,Sum.elim_inl,sum_const_zero,zero_add,
    add_zero,Fintype.sum_prod_type,hl,← mul_sum,gap,sub_zero,Fintype.expect_eq_sum_div_card]
  have h : (Fintype.card I:ℝ) ≠ 0 := by positivity
  field_simp

variable [DecidableEq V] (u : Cube V)

omit [Nonempty I] in
lemma factor_size : (∑ e, P.factor u s e) = Fintype.card (City s) := by
  have h := (P.road (P.yes u) (Equiv.refl _) s).sum_deg (P.factor u s)
  simp only [P.two,sum_const,card_univ,smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h.symm.trans (Nat.mul_comm _ _))

lemma sum_prices {θ : ℝ} (g : Geometry (P.host σ s) (P.graph b σ s)) (hp : 0 < θ) (hu : θ ≤ 1) :
    (P.physical (P.yes u) σ s).sumCost (P.factor u s)
      (priceDist (P.host σ s) (P.graph b σ s) θ) =
    Fintype.card (City s) + 4*θ*Fintype.card I*gap 0 b (P.yes u) := by
  have he (e) : (P.factor u s e:ℝ) * delta b (P.yes u) s θ e = delta b (P.yes u) s θ e := by
    rcases e with e|((a|a)|e) <;> simp [factor,Bundle.put,delta]
  rw [sumCost,← P.factor_size s u,← sum_delta b (P.yes u) s θ,Nat.cast_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [P.edge_delta b _ σ s g hp hu,mul_add,mul_one,he]

variable {P s u} {J : Finset I}

theorem column (h : (P.before u s).Marks (P.factor u s) (tip s) J) :
    ∃ C : Tour (City s), (∀ x, (P.graph (P.yes u) (spliceAt J) s).Adj x (C.visit x)) ∧
      ∀ (b : Cube I) (θ : ℝ), 0 < θ → θ ≤ 1 →
      C.cost (priceDist (P.host (spliceAt J) s) (P.graph b (spliceAt J) s) θ) =
        Fintype.card (City s) + 4*θ*Fintype.card I*gap 0 b (P.yes u) := by
  obtain ⟨C,hc,hcost⟩ := selected_tour h
  let p := rename (P.yes u) s
  refine ⟨C.map p,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := p.surjective x
    rw [Tour.map_visit]
    apply ((P.road (P.yes u) (spliceAt J) s).adj_change p _ _).mpr
    obtain ⟨e,_,he⟩ := hc x
    refine ⟨?_,e,he⟩
    have hn := (P.road_simple (P.yes u) (spliceAt J) s).ne e
    rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
    · rwa [ha,hb] at hn
    · exact (by rw [ha,hb] at hn; exact hn.symm)
  · intro b θ hp hu
    have g := geometry h b
    rw [Tour.cost_map,hcost _ (fun x y => (g.metric hp).symm _ _)]
    exact P.sum_prices b (spliceAt J) s u g hp hu

end Hamilton.Network
