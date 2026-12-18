module

public import Lemmata.BoundedIndependence.LPPCP.Applications.Clauses

/-! Weighted frequency-two set cover and pair hitting set, and the final
amplifier application with no input-hardness or verifier hypotheses. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Finset
open scoped Classical
namespace LPPCP.Conflict
namespace Host
variable {X J V : Type} [Fintype J] (D : Host X J V)

abbrev Item := {e : Vertex J × Vertex J // D.graph.Adj e.1 e.2}

def pair (e : D.Item) : Finset (Vertex J) := {e.val.1,e.val.2}
def star (a : Vertex J) := univ.filter (fun e : D.Item => a ∈ D.pair e)

def Covers (S : Finset (Vertex J)) := ∀ e : D.Item, ∃ a ∈ S, e ∈ D.star a
def Hits (S : Finset (Vertex J)) := ∀ e : D.Item, (S ∩ D.pair e).Nonempty

lemma frequency (e : D.Item) : (D.pair e).card = 2 ∧
    (univ.filter (fun a => e ∈ D.star a)).card = 2 := by
  have he : (univ.filter (fun a => e ∈ D.star a)) = D.pair e := by ext; simp [star]
  rw [he]; simp [pair,e.property.ne]

lemma hits_iff (S : Finset (Vertex J)) : D.Hits S ↔ D.Covers S := by
  unfold Hits Covers; apply forall_congr'; intro e; simp [star,Finset.Nonempty]

lemma covers_iff (S : Finset (Vertex J)) : D.Covers S ↔ D.graph.IsVertexCover ↑S := by
  constructor
  · intro h a b hab
    obtain ⟨v,hv,he⟩ := h ⟨(a,b),hab⟩
    simp [star,pair] at he; rcases he with rfl|rfl <;> simp [hv]
  · intro h e
    rcases h e.property with hl|hr
    · exact ⟨e.val.1,hl,by simp [star,pair]⟩
    · exact ⟨e.val.2,hr,by simp [star,pair]⟩

def Sets (u v H : ℝ) : Prop :=
  (∀ x S, D.Covers S ∨ D.Hits S →
    (1+(v-u)/8)*((∑ a, D.price x a) - (Fintype.card J:ℝ)*(1-u)) ≤ D.profit x S) ∧
  Requires (fun x (S : Subtype D.Covers) => D.minSlack u x S.val) H ∧
  Requires (fun x (S : Subtype D.Hits) => D.minSlack u x S.val) H

theorem sets {u v H : ℝ} (h : Result _ _ _ D u v H) : D.Sets u v H := by
  refine ⟨fun x S he => h.min x ⟨S,(D.covers_iff S).mp (he.elim id (D.hits_iff S).mp)⟩,?_,?_⟩
  · have hh : D.Covers = (fun S : Finset _ => D.graph.IsVertexCover ↑S) :=
      funext fun _ => propext (D.covers_iff _)
    rw [hh]; exact h.hard.2.2
  · have hh : D.Hits = (fun S : Finset _ => D.graph.IsVertexCover ↑S) :=
      funext fun _ => propext ((D.hits_iff _).trans (D.covers_iff _))
    rw [hh]; exact h.hard.2.2
end Host

open Quadratic

theorem other_targets {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c s κ : ℝ), 1 ≤ L ∧ 0 < κ ∧
      0 < mix 1 d*c/(K+1:ℝ) ∧ mix 1 d*c/(K+1:ℝ) < mix 1 d*s/(K+1:ℝ) ∧
      mix 1 d*s/(K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      let H := Real.exp (κ*((n*L:ℕ):ℝ)^(1/14:ℝ))
      ∃ (A : Amplified (3*n) (n*L) L (sampleSize (n*L) γ) K d t ρ c s H)
        (hM : 0 < sampleSize (n*L) γ),
        let D := targetHost A hM
        D.Clauses (mix 1 d*c/(K+1:ℝ)) (mix 1 d*s/(K+1:ℝ)) H ∧
        D.Sets (mix 1 d*c/(K+1:ℝ)) (mix 1 d*s/(K+1:ℝ)) H := by
  intro γ
  obtain ⟨L,K,d,t,c,s,κ,hL,hκ,hc,hcs,hs,h⟩ := from_pcp hρ hr
  refine ⟨L,K,d,t,c,s,κ,hL,hκ,hc,hcs,hs,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨A,hM,ha⟩ := hn
  have hR := A.Q.tapes
  have : Nonempty (Checks (sampleSize (n*L) γ) K A.Q.R 1 d) :=
    Fintype.card_pos_iff.mp (by rw [checks_card]; positivity)
  refine ⟨A,hM,Host.clauses _ ?_ (cost A hM) hcs hs,Host.sets _ ha⟩
  have he : Requires (output 1 d A.Q.C (eval A.Q.B ∘ rhs A.A A.b) c)
      (Real.exp (κ*((n*L:ℕ):ℝ)^(1/14:ℝ))) := fun _ _ _ _ _ => A.hard
  refine Bases.RS.rescale he assignment (by norm_num : (0:ℝ) < 1) ?_
  intro x w; rw [one_mul]; unfold targetHost output; rw [compiled_eq]
end LPPCP.Conflict
