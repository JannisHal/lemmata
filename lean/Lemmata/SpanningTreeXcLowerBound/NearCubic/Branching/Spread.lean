module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Finite counting check for the sampling argument in Section 1 of
notes/branching-factor-polylog-loss.md. All distributions in this file
are explicit finite sums.
-/

namespace BranchingSpread
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G E : Finset V} {p : ℝ}

def weight (G : Finset V) (p : ℝ) (W : Finset V) :=
  p ^ W.card * (1-p) ^ (G \ W).card

def ber (G : Finset V) (p : ℝ) (f : Finset V → ℝ) :=
  ∑ W ∈ G.powerset, weight G p W * f W

lemma weight_nonneg (h : 0 ≤ p) (h' : p ≤ 1) (W : Finset V) :
    0 ≤ weight G p W :=
  mul_nonneg (pow_nonneg h _) (pow_nonneg (sub_nonneg.mpr h') _)

lemma ber_mono {f g : Finset V → ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (hle : ∀ W ⊆ G, f W ≤ g W) : ber G p f ≤ ber G p g :=
  sum_le_sum (fun W hW => mul_le_mul_of_nonneg_left (hle W (mem_powerset.mp hW))
    (weight_nonneg h h' W))

lemma ber_const (G : Finset V) (p c : ℝ) : ber G p (fun _ => c) = c := by
  have mass : ∑ W ∈ G.powerset, weight G p W = 1 := by
    simpa [weight, prod_const] using
        (Finset.prod_add (fun _ => p) (fun _ => 1-p) G).symm
  rw [ber, ← sum_mul, mass, one_mul]

lemma ber_nonneg {f : Finset V → ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (hf : ∀ W ⊆ G, 0 ≤ f W) : 0 ≤ ber G p f :=
  (ber_const G p 0).ge.trans (ber_mono h h' hf)

lemma ber_insert {v : V} (hv : v ∉ G) (p : ℝ) (f : Finset V → ℝ) :
    ber (insert v G) p f = (1-p) * ber G p f +
      p * ber G p (fun W => f (insert v W)) := by
  unfold ber
  rw [sum_powerset_insert hv, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro W hW
    have hn : v ∉ W := fun h => hv ((mem_powerset.mp hW) h)
    have hdiff : insert v G \ W = insert v (G \ W) := by
      ext w
      by_cases he : w = v <;> simp [he, hn]
    simp only [weight, hdiff, card_insert_of_notMem (show v ∉ G \ W by simp [hv]), pow_succ]
    ring
  · apply sum_congr rfl
    intro W hW
    have hn : v ∉ W := fun h => hv ((mem_powerset.mp hW) h)
    have hdiff : insert v G \ insert v W = G \ W := by
      ext w
      by_cases he : w = v <;> simp [he, hv]
    simp only [weight, hdiff, card_insert_of_notMem hn, pow_succ]
    ring

lemma force_one {v : V} (hv : v ∈ G) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset V → ℝ)
    (hf : ∀ W, 0 ≤ f W) : p * ber G p (fun W => f (insert v W)) ≤ ber G p f := by
  conv => lhs; rw [← insert_erase hv, ber_insert (notMem_erase _ _)]
  conv => rhs; rw [← insert_erase hv, ber_insert (notMem_erase _ _)]
  simp only [insert_idem]
  linarith [mul_nonneg (sub_nonneg.mpr hp')
    (ber_nonneg (G := G.erase v) hp hp' (f := f) (fun W _ => hf W))]

lemma force_union (hEG : E ⊆ G) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset V → ℝ)
    (hf : ∀ W, 0 ≤ f W) :
    p ^ E.card * ber G p (fun W => f (E ∪ W)) ≤ ber G p f := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert v E hv ih =>
    have h' := insert_subset_iff.mp hEG
    have h := force_one h'.1 hp hp' (fun W => f (E ∪ W)) (fun W => hf _)
    simp only [union_insert] at h
    rw [card_insert_of_notMem hv, pow_succ, mul_assoc]
    simp only [insert_union]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hp _)).trans (ih h'.2)

/-- Explicit interchange of the trial average with a finite sum. -/
lemma ber_sum {ι : Type} (T : Finset ι) (f : ι → Finset V → ℝ) :
    ber G p (fun W => ∑ i ∈ T, f i W) = ∑ i ∈ T, ber G p (f i) := by
  unfold ber
  simp_rw [mul_sum]
  rw [sum_comm]

variable {m r : ℕ} {δ : ℝ} {family : Finset (Finset V)} {w : Finset V → ℝ}

def hits (family : Finset (Finset V)) (w : Finset V → ℝ) (J : Finset V) :=
  ∑ E ∈ family, if J ⊆ E then w E else 0

def overlap (Q E : Finset V) (r : ℕ) (u : ℝ) :=
  if r < (Q ∩ E).card then u else 0

lemma overlap_bound (hw : ∀ E ∈ family, 0 ≤ w E) (hδ : 0 ≤ δ)
    (hu : ∀ J, r < J.card → hits family w J ≤ δ)
    (Q : Finset V) (hQ : Q.card ≤ m) :
    (∑ E ∈ family, overlap Q E r (w E)) ≤ (2 : ℝ)^m * δ := by
  let part := fun (E J : Finset V) => if r < J.card ∧ J ⊆ E then w E else 0
  have hs : ∀ E ∈ family, overlap Q E r (w E) ≤ ∑ J ∈ Q.powerset, part E J := by
    intro E hE
    have hb : ∀ J ∈ Q.powerset, 0 ≤ part E J := by
      intro J _
      unfold part
      split
      · exact hw E hE
      · exact le_rfl
    unfold overlap
    split
    next hg =>
      have mem : Q ∩ E ∈ Q.powerset := mem_powerset.mpr inter_subset_left
      have hpart : part E (Q ∩ E) = w E := ite_eq_left ⟨hg,inter_subset_right⟩
      exact hpart.ge.trans (single_le_sum hb mem)
    next => exact sum_nonneg hb
  refine (sum_le_sum hs).trans ?_
  rw [sum_comm]
  have hs' : ∀ J ∈ Q.powerset, (∑ E ∈ family, part E J) ≤ δ := by
    intro J _
    by_cases hJ : r < J.card
    · simpa [part, hJ, hits] using hu J hJ
    · simpa [part, hJ] using hδ
  refine (sum_le_sum hs').trans ?_
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hQ) hδ

def dropped (pick : Finset V → Finset V) (E W : Finset V) (r : ℕ) (u : ℝ) :=
  if r < (pick (E ∪ W) \ W).card then u else 0

lemma one_set_loss (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w E)
    (hEG : E ⊆ G) (hE : E.card ≤ m) (pick : Finset V → Finset V)
    (hs : ∀ Y, pick Y ⊆ Y) :
    p^m * ber G p (fun W => dropped pick E W r (w E)) ≤
        ber G p (fun Y => overlap (pick Y) E r (w E)) := by
  have hl : ∀ Y, 0 ≤ overlap (pick Y) E r (w E) := by
    intro Y
    unfold overlap
    split <;> simp_all
  refine le_trans ?_ (force_union hEG hp hp' (fun Y => overlap (pick Y) E r (w E)) hl)
  apply mul_le_mul (pow_le_pow_of_le_one hp hp' hE) _ _ (pow_nonneg hp _)
  · apply ber_mono hp hp'
    intro W _
    unfold dropped
    split
    next hd =>
      have hsub : pick (E ∪ W) \ W ⊆ pick (E ∪ W) ∩ E := by
        intro x hx
        obtain ⟨hin,hout⟩ := mem_sdiff.mp hx
        exact mem_inter.mpr ⟨hin, (mem_union.mp (hs _ hin)).resolve_right hout⟩
      exact (ite_eq_left (lt_of_lt_of_le hd (card_le_card hsub))).ge
    next => exact hl _
  · apply ber_nonneg hp hp'
    intro W _
    unfold dropped
    split <;> simp_all

/-- The one-trial mass loss inequality. There is no independence assumption on
the remaining sets. Only the Bernoulli trial is averaged. -/
theorem trial (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hw : ∀ E ∈ family, 0 ≤ w E) (hδ : 0 ≤ δ)
    (hfamily : ∀ E ∈ family, E ⊆ G ∧ E.card ≤ m)
    (hu : ∀ J, r < J.card → hits family w J ≤ δ)
    (pick : Finset V → Finset V) (hs : ∀ Y, pick Y ⊆ Y)
    (hc : ∀ Y, (pick Y).card ≤ m) :
    p^m * ber G p (fun W => ∑ E ∈ family, dropped pick E W r (w E)) ≤
        (2 : ℝ)^m * δ := by
  rw [ber_sum (f := fun E W => dropped pick E W r (w E)), mul_sum]
  have h := sum_le_sum (s := family) (fun E hE =>
    one_set_loss (r := r) hp hp' (hw E hE) (hfamily E hE).1 (hfamily E hE).2 pick hs)
  refine h.trans ?_
  rw [← ber_sum (f := fun E Y => overlap (pick Y) E r (w E))]
  refine le_trans ?_ (ber_const G p ((2 : ℝ)^m * δ)).le
  exact ber_mono hp hp' (fun Y _ => overlap_bound hw hδ hu (pick Y) (hc Y))

end
end BranchingSpread

namespace BranchingSpread
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G : Finset V} {p q : ℝ}

lemma ber_lin (p a b : ℝ) (f g : Finset V → ℝ) :
    ber G p (fun W => a * f W + b * g W) = a * ber G p f + b * ber G p g := by
  unfold ber
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma ber_scale (p a : ℝ) (f : Finset V → ℝ) :
    ber G p (fun W => a * f W) = a * ber G p f := by
  unfold ber
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma ber_union (G : Finset V) (p q : ℝ) (f : Finset V → ℝ) :
    ber G (p + q - p*q) f =
    ber G p (fun W => ber G q (fun R => f (W ∪ R))) := by
  induction G using Finset.induction_on generalizing f with
  | empty => simp [ber, weight]
  | @insert x G hx ih =>
    rw [ber_insert hx, ber_insert hx, ih, ih]
    simp_rw [ber_insert hx, union_insert, insert_union, insert_idem]
    rw [ber_lin, ber_lin]
    ring

lemma rate_mono (f : Finset V → ℝ) (hf : ∀ A B, A ⊆ B → f B ≤ f A)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : ber G q f ≤ ber G p f := by
  induction G using Finset.induction_on generalizing f with
  | empty => simp [ber, weight]
  | @insert x G hx ih =>
    let g : Finset V → ℝ := fun W => f (insert x W)
    have h₁ := ih f hf
    have h₂ := ih g (fun A B h => hf _ _ (insert_subset_insert x h))
    have h₃ : ber G p g ≤ ber G p f :=
      ber_mono hp (hpq.trans hq) (fun W _ => hf _ _ (subset_insert _ _))
    rw [ber_insert hx, ber_insert hx]
    change (1-q) * ber G q f + q * ber G q g ≤ (1-p) * ber G p f + p * ber G p g
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left h₂ (hp.trans hpq),
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hpq)]

/-- Repeating trials only needs an additive upper bound on their total rate.
Good trials can be chosen adaptively after the samples are observed. -/
lemma amplify (f : Finset V → ℝ) (hf : ∀ A B, A ⊆ B → f B ≤ f A)
    (hf₁ : ∀ W, f W ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (ε u : ℝ) (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (bad : Finset V → ℝ) (hbad : ∀ W, bad W = 0 ∨ bad W = 1)
    (hprob : ber G p bad ≤ u)
    (hgood : ∀ W ⊆ G, bad W = 0 → ber G q (fun R => f (W ∪ R)) ≤ ε)
    (j : ℕ) (hrate : q + j*p ≤ 1) : ber G (q + j*p) f ≤ ε + u^j := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero] at *
    refine (ber_mono hq hrate (g := fun _ => 1) (fun W _ => hf₁ W)).trans ?_
    rw [ber_const]
    linarith
  | succ j ih =>
    rw [Nat.cast_succ] at hrate ⊢
    let q' := q + j*p
    have hq' : 0 ≤ q' := by unfold q'; positivity
    have hup : q' ≤ 1 := by unfold q'; linarith
    have hqlo : q ≤ q' := le_add_of_nonneg_right (by positivity)
    have hstep : 0 ≤ p + q' - p*q' := by nlinarith
    have hstep' : p + q' - p*q' ≤ q + (j + 1)*p := by
      unfold q' at *
      nlinarith
    have hsingle : ∀ W ⊆ G, ber G q' (fun R => f (W ∪ R)) ≤
        1*ε + u^j * bad W := by
      intro W hW
      rcases hbad W with hzero | hone
      · rw [hzero, mul_zero, add_zero, one_mul]
        exact (rate_mono (fun R => f (W ∪ R))
          (fun A B h => hf _ _ (union_subset_union (Subset.refl W) h))
          hq hqlo hup).trans (hgood W hW hzero)
      · rw [hone, mul_one, one_mul]
        exact (ber_mono hq' hup (fun R _ => hf R (W ∪ R) subset_union_right)).trans (ih hup)
    refine (rate_mono f hf hstep hstep' hrate).trans ?_
    rw [ber_union]
    refine (ber_mono hp hp' hsingle).trans ?_
    rw [ber_lin p 1 (u^j) (fun _ => ε) bad, ber_const, one_mul, pow_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hprob (pow_nonneg hu _))

end
end BranchingSpread

namespace BranchingSpread
open Finset
noncomputable section
variable {V : Type} [DecidableEq V]
variable {G W : Finset V} {m r : ℕ} {φ : ℕ → ℝ}
variable {family : Finset (Finset V)} {w : Finset V → ℝ}

structure State (G : Finset V) (φ : ℕ → ℝ) (m : ℕ) (family : Finset (Finset V))
    (w : Finset V → ℝ) : Prop where
  nonneg : ∀ E ∈ family, 0 ≤ w E
  ground : ∀ E ∈ family, E ⊆ G ∧ E.card ≤ m
  spread : ∀ J : Finset V, hits family w J ≤ φ J.card

def miss (T : Finset (Finset V)) (W : Finset V) : ℝ :=
  if ∃ E ∈ T, E ⊆ W then 0 else 1

lemma miss_mono (T : Finset (Finset V)) (A B : Finset V) (h : A ⊆ B) :
    miss T B ≤ miss T A := by
  unfold miss
  split
  · split <;> norm_num
  next hno =>
    have hno' : ¬ ∃ E ∈ T, E ⊆ A := by
      rintro ⟨E,hE,hs⟩
      exact hno ⟨E,hE,hs.trans h⟩
    rw [ite_eq_right hno']

lemma choose_fragments (hs : State G φ m family w) :
    ∃ pick : Finset V → Finset V, (∀ Y, pick Y ⊆ Y) ∧
      (∀ Y, (pick Y).card ≤ m) ∧
      (∀ E ∈ family, ∀ W, pick (E ∪ W) ∈ family) := by
  classical
  let h : ∀ Y : Finset V, ∃ F : Finset V, F ⊆ Y ∧ F.card ≤ m ∧
       ((∃ E ∈ family, E ⊆ Y) → F ∈ family) := by
    intro Y
    by_cases hY : ∃ E ∈ family, E ⊆ Y
    · obtain ⟨E,hE,hEY⟩ := hY
      exact ⟨E,hEY,(hs.ground E hE).2,fun _ => hE⟩
    · exact ⟨∅,empty_subset _,by simp,fun h' => (hY h').elim⟩
  let pick := fun Y => Classical.choose (h Y)
  have hp := fun Y => Classical.choose_spec (h Y)
  exact ⟨pick,fun Y => (hp Y).1,fun Y => (hp Y).2.1,fun E hE W =>
    (hp (E ∪ W)).2.2 ⟨E,hE,subset_union_left⟩⟩

def transport (A : Finset (Finset V)) (w : Finset V → ℝ)
    (g : Finset V → Finset V) (F : Finset V) := ∑ E ∈ A with g E = F, w E

lemma transport_hits (A : Finset (Finset V)) (w : Finset V → ℝ)
    (g : Finset V → Finset V) (J : Finset V) :
    hits (A.image g) (transport A w g) J =
     ∑ E ∈ A, if J ⊆ g E then w E else 0 := by
  unfold hits
  apply sum_image' (fun E => if J ⊆ g E then w E else 0)
  intro E hE
  unfold transport
  trans ∑ F ∈ A with g F = g E, if J ⊆ g E then w F else 0
  · rw [sum_ite_irrel, sum_const_zero]
  apply sum_congr rfl
  intro F hF
  rw [(mem_filter.mp hF).2]

lemma move_mass (hs : State G φ m family w) (pick : Finset V → Finset V)
    (hsub : ∀ Y, pick Y ⊆ Y)
    (hpick : ∀ E ∈ family, ∀ W, pick (E ∪ W) ∈ family)
    (W : Finset V) (r : ℕ) :
    ∃ T : Finset (Finset V), ∃ w' : Finset V → ℝ,
      State G φ r T w' ∧
      (∑ F ∈ T, w' F) + (∑ E ∈ family, dropped pick E W r (w E)) =
          (∑ E ∈ family, w E) ∧
      (∀ R, miss family (W ∪ R) ≤ miss T R) := by
  let g : Finset V → Finset V := fun E => pick (E ∪ W) \ W
  let T := family.filter (fun E => (g E).card ≤ r)
  have ht : T ⊆ family := filter_subset _ _
  have hge : ∀ E, g E ⊆ E := by
    intro E z hz
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
    exact (mem_union.mp (hsub _ hin)).resolve_right hout
  refine ⟨T.image g, transport T w g, ⟨?_,?_,?_⟩,?_,?_⟩
  · intro F _
    exact sum_nonneg (fun E hE => hs.nonneg E (ht (mem_filter.mp hE).1))
  · intro F hF
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hF
    exact ⟨(hge E).trans (hs.ground E (ht hE)).1, (mem_filter.mp hE).2⟩
  · intro J
    rw [transport_hits]
    refine le_trans ?_ (hs.spread J)
    unfold hits
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun E => if J ⊆ E then w E else 0)
      ht (fun E hE _ => ?_))
    · apply sum_le_sum
      intro E hE
      split
      next hJ => rw [ite_eq_left (hJ.trans (hge E))]
      next => split <;> first | exact le_rfl | exact hs.nonneg E (ht hE)
    · split <;> first | exact le_rfl | exact hs.nonneg E hE
  · have ht' : (∑ F ∈ T.image g, transport T w g F) = ∑ E ∈ T, w E :=
      sum_image' w (fun E _ => rfl)
    rw [ht']
    unfold T
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro E _
    unfold dropped g
    split
    next h => rw [ite_eq_right (not_lt.mpr h), add_zero]
    next h => rw [ite_eq_left (not_le.mp h), zero_add]
  · intro R
    unfold miss
    split
    · split <;> norm_num
    next hno =>
      rw [ite_eq_right]
      rintro ⟨F,hF,hsR⟩
      obtain ⟨E,hE,rfl⟩ := mem_image.mp hF
      apply hno
      refine ⟨pick (E ∪ W), hpick E (ht hE) W, ?_⟩
      intro z hz
      by_cases hW : z ∈ W
      · exact mem_union_left _ hW
      · exact mem_union_right _ (hsR (mem_sdiff.mpr ⟨hz,hW⟩))

end
end BranchingSpread

namespace BranchingSpread
open Finset
noncomputable section
variable {V : Type} [DecidableEq V]
variable {G : Finset V} {m r : ℕ} {φ : ℕ → ℝ}
variable {p q a d δ u ε : ℝ}

/-- Success bound uniform over the subprobabilities present at a stage.
Mass is a lower bound, and no normalization is imposed. -/
def Bound (G : Finset V) (φ : ℕ → ℝ) (m : ℕ) (mass rate err : ℝ) : Prop :=
  ∀ family : Finset (Finset V), ∀ w : Finset V → ℝ, State G φ m family w →
    mass ≤ ∑ E ∈ family, w E → ber G rate (miss family) ≤ err

theorem terminal (h : 0 < a) (G : Finset V) (φ : ℕ → ℝ) (q : ℝ) : Bound G φ 0 a q 0 := by
  intro T w ht hmass
  have hne : T.Nonempty := by
    by_contra! he
    simp [he] at hmass
    linarith
  obtain ⟨E,hE⟩ := hne
  have hE' : E = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (ht.ground E hE).2)
  have hmiss : miss T = fun _ => 0 :=
    funext (fun W => ite_eq_left ⟨E,hE,hE'.symm ▸ empty_subset W⟩)
  rw [hmiss, ber_const]

lemma markov (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : Finset V → ℝ) (hf : ∀ W, 0 ≤ f W) (hd : 0 < d)
    (hsmall : ber G p f ≤ d*u) :
    ber G p (fun W => if d < f W then (1 : ℝ) else 0) ≤ u := by
  apply le_of_mul_le_mul_left _ hd
  rw [← ber_scale]
  refine le_trans (ber_mono hp hp' ?_) hsmall
  intro W _
  split
  · rw [mul_one]
    exact le_of_lt (by assumption)
  · rw [mul_zero]
    exact hf W

/-- One whole stage, including retries. The inputs are numerical budgets
and the uniform result on strictly smaller surviving sets. -/
theorem step (base : Bound G φ r a q ε)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hd : 0 < d) (hu : 0 ≤ u)
    (hφ : ∀ b, r < b → φ b ≤ δ)
    (hsmall : (2 : ℝ)^m * δ ≤ p^m * (d*u))
    (j : ℕ) (hrate : q + j*p ≤ 1) :
    Bound G φ m (a + d) (q + j*p) (ε + u^j) := by
  intro family w hs hmass
  obtain ⟨pick,hsub,hcard,hpick⟩ := choose_fragments hs
  let loss := fun W => ∑ E ∈ family, dropped pick E W r (w E)
  have hnon : ∀ W, 0 ≤ loss W := by
    intro W
    apply sum_nonneg
    intro E hE
    unfold dropped
    split <;> first | exact hs.nonneg E hE | exact le_rfl
  have hmean : ber G p loss ≤ d * u := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hp m)
    exact (trial hp.le hp' hs.nonneg hδ hs.ground
      (fun J hJ => (hs.spread J).trans (hφ _ hJ)) pick hsub hcard).trans hsmall
  have hb := markov hp.le hp' loss hnon hd hmean
  have hq' : q ≤ 1 := by
    exact le_trans (le_add_of_nonneg_right (by positivity)) hrate
  apply amplify (miss family) (miss_mono family) (by intro W; unfold miss; split <;> norm_num)
    hp.le hp' hq ε u hε hu _ (by intro W; split <;> simp) hb _ j hrate
  intro W _ hgood
  have hle : loss W ≤ d := by
    by_contra! hgt
    simp [hgt] at hgood
  obtain ⟨T,w',hs',hmass',hmiss⟩ := move_mass hs pick hsub hpick W r
  refine (ber_mono hq hq' (fun R _ => hmiss R)).trans (base T w' hs' ?_)
  unfold loss at hle
  linarith

end
end BranchingSpread

namespace BranchingSpread
open Finset
noncomputable section

/-- A potential charging the number of stages to the logarithm and the
extra independent trials within a stage to the reciprocal term. -/
def budget (T X m : ℕ) : ℝ :=
  2 * T * Real.log ((m : ℝ)+1) + 4*T*X*(m/((m : ℝ)+1))

lemma budget_nonneg (T X m : ℕ) : 0 ≤ budget T X m := by
  have hl := Real.log_nonneg (show 1 ≤ (m : ℝ)+1 by simp)
  unfold budget
  positivity

lemma charge {m r T X j : ℝ} (hm : 1 ≤ m) (hr : 0 ≤ r) (hrm : r ≤ m)
    (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hcut : r * T + m ≤ m * T) (hj : (j - 1)*m ≤ X) :
    (2*T*Real.log (r+1) + 4*T*X*(r/(r+1))) + j ≤
      2*T*Real.log (m+1) + 4*T*X*(m/(m+1)) := by
  have hm0 : 0 < m := by linarith
  have hl := Real.log_le_sub_one_of_pos (x := (r+1)/(m+1)) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hl
  have hlog : 1 ≤ 2*T*Real.log (m+1)-2*T*Real.log (r+1) := by
    have haux : 1 ≤ 2*T*(1-(r+1)/(m+1)) := by
      field_simp
      linarith
    linarith [mul_le_mul_of_nonneg_left hl hT]
  have hrec : 1/m ≤ 4*T*(m/(m+1)-r/(r+1)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hcut hm0.le,
      mul_le_mul_of_nonneg_left hrm hm0.le]
  have hj' : j - 1 ≤ X*(1/m) := by
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hm0).mpr hj
  linarith [mul_le_mul_of_nonneg_left hrec hX]

lemma charge_nat {m T : ℕ} (X : ℕ) (hm : 0 < m) (hT : 0 < T) :
    let r := m*(T-1)/T
    let j := X/m + 1
    r < m ∧ T * (m-(r+1)) ≤ m ∧ X ≤ m*j ∧
    budget T X r + (j : ℝ) ≤ budget T X m := by
  let r := m*(T-1)/T
  have hid : m*(T-1) + m = m*T := by
    have he := congrArg (fun b => m*b) (Nat.sub_add_cancel hT)
    simpa [mul_add] using he
  have hcut : r*T + m ≤ m*T := by
    unfold r
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) m).trans hid.le
  have hrm : r < m := by
    by_contra! hh
    have hu := Nat.mul_le_mul_right T hh
    omega
  refine ⟨hrm,?_,(Nat.lt_mul_div_succ X hm).le,?_⟩
  · have hu : m*(T-1) < T * (r+1) := Nat.lt_mul_div_succ _ hT
    change T * (m-(r+1)) ≤ m
    rw [Nat.mul_sub, Nat.mul_comm T m]
    omega
  · unfold budget
    apply charge (by exact_mod_cast hm) (by positivity) (by exact_mod_cast hrm.le)
      (by positivity) (by positivity) (by exact_mod_cast hcut)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact_mod_cast Nat.div_mul_le_self X m

end
end BranchingSpread

namespace BranchingSpread
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G : Finset V} {φ : ℕ → ℝ}
variable {m r T X : ℕ} {a a' q q' ε ε' A K : ℝ}

lemma relax (h : Bound G φ m a q ε) (ha : a ≤ a') (hε : ε ≤ ε')
    (hq : 0 ≤ q) (hqq' : q ≤ q') (hq' : q' ≤ 1) : Bound G φ m a' q' ε' := by
  intro family w hs hmass
  exact (rate_mono (miss family) (miss_mono family) hq hqq' hq').trans
    ((h family w hs (ha.trans hmass)).trans hε)

def minMass (m : ℕ) : ℝ := 1 - (1/2)*(1/4 : ℝ)^m

lemma renew (hrm : r < m) : minMass r + (1/4:ℝ)^m ≤ minMass m := by
  have h := pow_le_pow_of_le_one (show 0 ≤ (1/4:ℝ) by norm_num)
    (by norm_num) (show r+1 ≤ m from hrm)
  rw [pow_succ] at h
  unfold minMass
  linarith [pow_nonneg (show 0 ≤ (1/4:ℝ) by norm_num) r]

lemma scale (hA : 1 ≤ A) (hK : 1 ≤ K) (hle : K ≤ A^T) (hrm : r < m)
    (hcut : T * (m-(r+1)) ≤ m) :
    (2:ℝ)^m * (1/K)^(r+1) ≤ (128*A/K)^m * ((1/4)^m * (1/16)^m) := by
  have hK' : 0 < K := by linarith
  have hdiff : K^(m-(r+1)) ≤ A^m := by
    refine (pow_le_pow_left₀ hK'.le hle (m-(r+1))).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hA hcut
  have hpow := mul_le_mul_of_nonneg_right hdiff (pow_nonneg hK'.le (r+1))
  rw [← pow_add, Nat.sub_add_cancel (show r+1 ≤ m from hrm)] at hpow
  rw [← mul_pow, ← mul_pow, show 128*A/K * (1/4*(1/16)) = 2*A/K by ring,
    one_div_pow, div_pow, mul_pow]
  field_simp
  simpa [mul_comm] using hpow

theorem schedule (G : Finset V) (X : ℕ)
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hle : K ≤ A^T) (hT : 0 < T)
    (hp : 128*A/K ≤ 1)
    (hrate : budget T X m * (128*A/K) ≤ 1) :
    Bound G (fun b => (1/K)^b) m (minMass m)
      (budget T X m * (128*A/K)) ((m : ℝ)*(1/16)^X) := by
  have hA' : 0 < A := by linarith
  have hK' : 0 < K := by linarith
  let p := 128*A/K
  have hp0 : 0 < p := by unfold p; positivity
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      simp only [Nat.cast_zero, zero_mul]
      exact terminal (by norm_num [minMass]) _ _ _
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    let r := m*(T-1)/T
    let j := X/m+1
    obtain ⟨hrm,hcut,hX,hcost⟩ := charge_nat X hm' hT
    have hcost' : budget T X r * p + j*p ≤ budget T X m * p := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hcost hp0.le
    have hrate' := hcost'.trans hrate
    have hbudget := budget_nonneg T X r
    have base := ih r hrm ((le_add_of_nonneg_right (by positivity)).trans hrate')
    have hs := step (u := (1/16)^m) (d := (1/4)^m) (m := m) base hp0 hp
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (fun _ hb => pow_le_pow_of_le_one (by positivity)
        (by rw [div_le_iff₀ hK']; simpa using hK)
        (show r+1 ≤ _ from hb))
      (scale hA hK hle hrm hcut) j hrate'
    apply relax hs (renew hrm) _ (by positivity) hcost' hrate
    rw [← pow_mul]
    have hprob := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/16 by norm_num)
      (by norm_num) (show X ≤ m*j from hX)
    have hstep' : (r : ℝ)+1 ≤ m := by exact_mod_cast (show r+1 ≤ m from hrm)
    linarith [mul_le_mul_of_nonneg_right hstep' (show 0 ≤ (1/16:ℝ)^X by positivity)]

/-- A distribution whose inclusion probabilities for J are bounded by K^(-|J|)
is hit by a half sample with the indicated high probability. No restriction on
set sizes other than the ambient upper bound m is implicit. -/
theorem finite_sampling
    {family : Finset (Finset V)} {w : Finset V → ℝ}
    (hw : ∀ E ∈ family, 0 ≤ w E) (hmass : (∑ E ∈ family, w E) = 1)
    (hground : ∀ E ∈ family, E ⊆ G ∧ E.card ≤ m)
    (hspread : ∀ J : Finset V, hits family w J ≤ (1/K)^J.card)
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hle : K ≤ A^T) (hT : 0 < T)
    (hp : 128*A/K ≤ 1)
    (hrate : budget T X m * (128*A/K) ≤ 1/2) :
    ber G (1/2) (miss family) ≤ (m : ℝ)*(1/16)^X := by
  have hA' : 0 < A := by linarith
  have hK' : 0 < K := by linarith
  have hs := schedule G X hA hK hle hT hp (hrate.trans (by norm_num))
  have hn : 0 ≤ budget T X m * (128*A/K) :=
    mul_nonneg (budget_nonneg T X m) (by positivity)
  have hfin := relax hs (a' := 1) (by unfold minMass; exact sub_le_self _ (by positivity))
    le_rfl hn hrate (by norm_num)
  exact hfin family w ⟨hw,hground,hspread⟩ hmass.ge

end
end BranchingSpread

end Lemmata.SpanningTreeXcLowerBound
