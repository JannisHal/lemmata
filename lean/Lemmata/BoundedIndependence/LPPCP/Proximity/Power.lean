module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Tests
public import Lemmata.BoundedIndependence.OAI.Computability.UniqueGames.PCP.FinalConstantsLemmas

/-! Read back the preprocessed labels using bounded neighborhoods. The same
pointwise modal decoder as in the walk bound is exact on the honest lift. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP
open PoweringWalks PoweringLabels PoweringOpinions PoweringTest
namespace LPPCP.Near.Power

abbrev Letter (D : Type) (N : ℕ) := PaddedLabel D (2*N+1) Lab
abbrev Index (D : Type) (N : ℕ) := (Fin N → D) × (Letter D N → Bool)
abbrev Events (V D : Type) (N : ℕ) := AlphabetGraph.Event (Dart V D (2*N)) (Letter D N)
abbrev Bits (V D : Type) (N : ℕ) := AlphabetGraph.Address V (Dart V D (2*N)) (Letter D N)

variable {V D A : Type} (G : PortGraph V D) (P : Edge V D → Lab → Lab → Bool) (N : ℕ)

def powered := poweredGraph G P (2*N) (classicalSelector G (2*N+1))

variable [Fintype (Letter D N)] [DecidableEq (Letter D N)]

def tests : Test (Events V D N) (Bits V D N) := AlphabetGraph.verifier (powered G P N)

private lemma nearest_honest [Fintype A] [DecidableEq A] [Nonempty A] (a : A) :
    CodeComposition.nearest (CodeComposition.codeword a) = a := by
  by_contra h
  have hw := CodeComposition.distance_from_other_codeword (CodeComposition.codeword a) (Ne.symm h)
  rw [CodeComposition.relativeDistance_self] at hw; norm_num at hw

private lemma mode_honest {I : Type} [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
    (f : I → A) (a : A) (h : ∀ i, f i = a) : PoweringDecoding.mode f = a := by
  classical
  by_contra he
  have hh := PoweringDecoding.mode_mass_lower f
  have hne (i) : f i ≠ PoweringDecoding.mode f := by rw [h]; exact Ne.symm he
  simp only [PoweringDecoding.mass,ite_eq_right (hne _),Finset.expect_const_zero] at hh
  exact (not_lt.mpr hh) (by positivity)

variable [Fintype D] [Nonempty D]

def read (b : Bits V D N → Bool) : V → Lab :=
  decoded G (2*N+1) N (classicalSelector G (2*N+1))
    (AlphabetGraph.decodedLabeling b) (fun _ => false)

def view (u : V) : View (Index D N) (Bits V D N) Lab where
  addr i := .inl (wordEnd G N u i.1, i.2)
  act f := PoweringDecoding.mode fun p : Fin N → D =>
    opinionAt G (2*N+1) (classicalSelector G (2*N+1))
      (fun _ => CodeComposition.nearest (fun τ => f (p,τ)))
      (fun _ => false) u (wordEnd G N u p)

omit [Nonempty D] in
lemma get_view (u : V) (b : Bits V D N → Bool) : (view G N u).get b = read G N b u := by
  unfold view View.get read decoded sampleOpinion
  apply congrArg PoweringDecoding.mode; funext p
  unfold opinionAt; split <;> rfl

lemma complete (ℓ : V → Lab) (h : ∀ e : Edge V D, P e (ℓ e.1) (ℓ (G.rot e).1) = true) :
    ∃ b, Good (tests G P N) b ∧ read G N b = ℓ := by
  let w := honestLabels G (2*N+1) ℓ
  let b := AlphabetGraph.honestAssignment (powered G P N) w
  refine ⟨b,AlphabetGraph.honest_event _ w (PoweringTest.perfect_completeness G P _ _ ℓ h),?_⟩
  have he : AlphabetGraph.decodedLabeling b = w := by
    funext u; exact nearest_honest (w u)
  unfold read; rw [he]; funext u
  apply mode_honest; intro p
  have hr : PoweringReach.ReachLE G (2*N+1) u (wordEnd G N u p) := ⟨N,by omega,p,rfl⟩
  exact opinionAt_honest G _ _ ℓ _ _ ⟨u, PoweringReach.reach_reverse hr⟩

variable [Fintype V] [Nonempty V]

omit [Nonempty D] [Nonempty V] in
lemma alphabet_bound (b : Bits V D N → Bool) :
    (SpectralReturn.mean fun d => PoweringMoment.bit
      ((powered G P N).edgeSatisfied (AlphabetGraph.decodedLabeling b) d = false)) ≤
      2048 * err (tests G P N) b := by
  have h := AlphabetGraph.average_gap (powered G P N) b
  rw [AlphabetGraph.expect_rejection_eq_count, AlphabetGraph.average_eq_count] at h
  rw [PoweringCounting.constraint_rejection_mean_eq_count]
  rw [mul_comm (2048:ℝ)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2048)).mp h

omit [Nonempty V] in
lemma size : Fintype.card V ≤ Fintype.card (Events V D N) ∧
    Fintype.card (Events V D N) + Fintype.card (Bits V D N) ≤
    (2 * Fintype.card D ^ (2*N+1) * (Fintype.card (AlphabetGraph.LocalEvent (Letter D N)) +
      2 ^ (Fintype.card (Letter D N) * Fintype.card (Letter D N))) +
        2 ^ Fintype.card (Letter D N)) * Fintype.card V := by
  unfold Events Bits
  rw [AlphabetGraph.card_address, AlphabetGraph.card_event, PoweringCounting.fintypeCard_dart]
  constructor
  · apply le_trans _ (Nat.le_mul_of_pos_right _ Fintype.card_pos)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity)); omega
  · exact le_of_eq (by ring)
end LPPCP.Near.Power
