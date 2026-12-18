module

public import Lemmata.BoundedIndependence.Stable.Lower
public import Lemmata.BoundedIndependence.OAI.Computability.UniqueGames.PCP.ZigzagGraphsLemmas
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Small-set mixing for a two-sided Tanner graph. Each dart is a distinct
edge, even for loops and parallel ports. The recursive zigzag family has a
fixed finite base; squaring and duplicating ports keep its construction local. -/
noncomputable section
open Finset OAI.UniqueGamesTheorem.Foundations.PCP PoweringWalks SpectralReturn
open scoped Classical
namespace Stable.Tanner
variable {X P : Type} [Fintype X] [Fintype P]

section
variable [DecidableEq X]
def mark (T : Finset X) (x : X) : ℝ := if x ∈ T then 1 else 0
lemma density (T : Finset X) : mean (mark T) = (T.card : ℝ)/Fintype.card X := by
  rw [mean_eq_sum_div_card]; simp [mark]

variable [Nonempty X] [Nonempty P]
lemma centered (T : Finset X) : energy (fun x => mark T x - mean (mark T)) ≤ mean (mark T) := by
  have h : energy (mark T) = mean (mark T) := by simp [energy,mark,ite_pow]; rfl
  rw [energy_sub_const,h]; nlinarith [sq_nonneg (mean (mark T))]

/-- On the larger shore, some vertex sends fewer than 2ε of its ports
back into the smaller shore. -/
lemma small {ε l : ℝ} (hε : 0 < ε) (hlam : l < ε) (G : PortGraph X P)
    (hc : SpectralCertificate G l) (S T : Finset X) (hne : S.Nonempty) (hst : T.card ≤ S.card)
    (ht : (T.card:ℝ) ≤ ε * Fintype.card X) :
    ∃ x ∈ S, ((univ.filter fun p => (G.rot (x,p)).1 ∈ T).card : ℝ) < 2*ε*Fintype.card P := by
  let a := mean (mark T)
  have ha : a ≤ ε := by unfold a; rw [density]; exact (div_le_iff₀ (by positivity)).mpr ht
  have hs : a ≤ mean (mark S) := by
    unfold a; rw [density,density]; exact div_le_div_of_nonneg_right (by exact_mod_cast hst) (by positivity)
  have hp : 0 < mean (mark S) := by
    rw [density]; exact div_pos (by exact_mod_cast card_pos.mpr hne) (by positivity)
  have he := hc.contraction (fun x => mark T x - a) (by rw [mean_sub,mean_const]; exact sub_self _)
  rw [operator_sub_const] at he
  have hl := he.trans (mul_le_mul_of_nonneg_left ((centered T).trans hs) (sq_nonneg l))
  by_contra! h
  have low : ε^2 * mean (mark S) ≤ energy (fun x => averagingOperator G (mark T) x - a) := by
    rw [← mean_mul_left,energy]
    apply mean_mono
    intro x
    by_cases hx : x ∈ S
    · have h₁ : 2*ε ≤ averagingOperator G (mark T) x := by
        rw [averagingOperator,Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity)]
        simp only [mark,sum_boole]
        exact h x hx
      rw [show mark S x = 1 from ite_eq_left hx,mul_one]
      exact pow_le_pow_left₀ hε.le (by linarith) _
    · rw [show mark S x = 0 from ite_eq_right hx,mul_zero]
      exact sq_nonneg _
  have hsq : l^2 < ε^2 := by nlinarith [hc.nonnegative]
  exact (mul_lt_mul_of_pos_right hsq hp).not_ge (low.trans hl)

end

def parallel (G : PortGraph X P) (M : ℕ) : PortGraph X (P × Fin M) :=
  let r (i : X × (P × Fin M)) := ((G.rot (i.1,i.2.1)).1,(G.rot (i.1,i.2.1)).2,i.2.2)
  let hi : Function.Involutive r := by
    rintro ⟨x,p,m⟩
    simp [r]
  ⟨hi.toPerm,hi⟩

lemma parallel_cert (G : PortGraph X P) {M : ℕ} (hm : 0 < M) {l : ℝ}
    (h : SpectralCertificate G l) : SpectralCertificate (parallel G M) l := by
  let : NeZero M := ⟨hm.ne'⟩
  refine ⟨h.nonnegative,h.lt_one,fun f hf => ?_⟩
  have he : averagingOperator (parallel G M) f = averagingOperator G f := by
    funext x
    change mean (fun q : P × Fin M => f (G.rot (x,q.1)).1) = _
    rw [mean_prod]; simp only [mean_const]; rfl
  rw [he]; exact h.contraction f hf

open ExpanderFamily
inductive Recursive : (P : Type) → (∀ i, PortGraph (Vertex i) P) → Prop where
  | start : Recursive Port family
  | square {P : Type} {f : ∀ i, PortGraph (Vertex i) P} (h : Recursive P f) :
      Recursive (P × P) (fun i => ZigzagGraphs.square (f i))

/-- A fixed number of squarings at every level of the same family. -/
structure Family (ε : ℝ) where
  PortType : Type
  [fin : Fintype PortType]
  [ne : Nonempty PortType]
  graph : ∀ i, PortGraph (Vertex i) PortType
  recursive : Recursive PortType graph
  eig : ℝ
  lt : eig < ε
  spec : ∀ i, SpectralCertificate (graph i) eig
attribute [instance] Family.fin Family.ne

lemma powered (n : ℕ) : ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P)
    (f : ∀ i, PortGraph (Vertex i) P), Recursive P f ∧ ∀ i, SpectralCertificate (f i) ((1/2:ℝ)^(2^n)) := by
  induction n with
  | zero =>
    refine ⟨Port,inferInstance,inferInstance,family,.start,fun i => ?_⟩
    simpa using family_certificate i
  | succ n ih =>
    obtain ⟨P,_,_,f,hr,h⟩ := ih
    refine ⟨P × P,inferInstance,inferInstance,fun i => ZigzagGraphs.square (f i),.square hr,fun i => ?_⟩
    rw [pow_succ,pow_mul]
    exact ZigzagSpectral.square_certificate _ _ (h i)

theorem families {ε : ℝ} (h : 0 < ε) : Nonempty (Family ε) := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨P,_,_,f,hr,hf⟩ := powered n
  have he : (1/2:ℝ)^(2^n) < ε := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (Nat.lt_two_pow_self (n := n)).le) hn
  exact ⟨⟨P,f,hr,_,he,hf⟩⟩
end Stable.Tanner
