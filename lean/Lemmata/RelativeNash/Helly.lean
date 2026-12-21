module

public import Lemmata.RelativeNash.Core
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Data.Finset.Option

@[expose] public section

/-!
Select a feasible distribution using only as many of the columns as the
number of allowed rows. The minimum of the squared norm is unique, so
Helly's theorem exposes a certificate without encoding any mixing weights.
-/

noncomputable section

namespace Lemmata.RelativeNash.Certificate
open Finset

variable {I J : Type} [Fintype I]

def feasible (A : J → I → ℝ) (b : ℝ) : Set (I → ℝ) :=
  {p | p ∈ distSet I ∧ ∀ j, avg p (A j) ≤ b}

def energy (p : I → ℝ) : ℝ := ∑ i, p i ^ 2

lemma convex_test (x : I → ℝ) (b : ℝ) :
    Convex ℝ {p | avg p x ≤ b} := by
  intro p hp q hq s t hs ht he
  change avg p x ≤ b at hp
  change avg q x ≤ b at hq
  change avg (s • p + t • q) x ≤ b
  rw [avg_mix]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp hs)
    (mul_le_mul_of_nonneg_left hq ht)).trans_eq (by rw [← add_mul, he, one_mul])

lemma convex_feasible (A : J → I → ℝ) (b : ℝ) : Convex ℝ (feasible A b) := by
  intro p hp q hq s t hs ht he
  exact ⟨convex_dist I hp.1 hq.1 hs ht he,
    fun j => convex_test (A j) b (hp.2 j) (hq.2 j) hs ht he⟩

lemma compact_feasible (A : J → I → ℝ) (b : ℝ) : IsCompact (feasible A b) := by
  change IsCompact (distSet I ∩ {p | ∀ j, avg p (A j) ≤ b})
  apply (compact_dist I).inter_right
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by unfold avg; fun_prop) continuous_const

lemma energy_eq (p q : I → ℝ) {s t : ℝ} (he : s+t=1) :
    energy (s • p + t • q) = s * energy p + t * energy q - s*t * energy (p-q) := by
  simp only [energy, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show t = 1-s by linarith]
  ring

lemma energy_nonneg (p : I → ℝ) : 0 ≤ energy p :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma convex_energy (b : ℝ) : Convex ℝ {p : I → ℝ | energy p < b} := by
  intro p hp q hq s t hs ht he
  change energy p < b at hp
  change energy q < b at hq
  change energy (s • p + t • q) < b
  rw [energy_eq p q he]
  apply lt_of_le_of_lt (sub_le_self _ (mul_nonneg (mul_nonneg hs ht) (energy_nonneg _)))
  calc
    _ ≤ s * max (energy p) (energy q) + t * max (energy p) (energy q) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    _ < b := by rw [← add_mul, he, one_mul]; exact max_lt hp hq

lemma energy_min (A : J → I → ℝ) (b : ℝ) (hne : (feasible A b).Nonempty) :
    ∃ p ∈ feasible A b, IsMinOn energy (feasible A b) p := by
  exact (compact_feasible A b).exists_isMinOn hne (by unfold energy; fun_prop)

lemma energy_unique {A : J → I → ℝ} {b : ℝ} {p q : I → ℝ}
    (hp : p ∈ feasible A b) (hq : q ∈ feasible A b)
    (hmin : IsMinOn energy (feasible A b) p) (hmin' : IsMinOn energy (feasible A b) q) :
    p = q := by
  have he : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have hmid : energy p ≤ energy ((1/2 : ℝ) • p + (1/2 : ℝ) • q) :=
    hmin (convex_feasible A b hp hq (by norm_num) (by norm_num) he)
  rw [energy_eq _ _ he] at hmid
  have hq' : energy q ≤ energy p := hmin' hp
  funext i
  have hi : (p i - q i)^2 ≤ energy (p-q) :=
    single_le_sum (f := fun j => ((p-q) j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith only [hmid,hq',hi,sq_nonneg (p i - q i)]

open Classical in
def select (A : J → I → ℝ) (b : ℝ) : I → ℝ :=
  if h : (feasible A b).Nonempty then (energy_min _ _ h).choose else 0

lemma select_eq {A : J → I → ℝ} {b : ℝ} {p : I → ℝ}
    (hp : p ∈ feasible A b) (hmin : IsMinOn energy (feasible A b) p) :
    select A b = p := by
  have hn : (feasible A b).Nonempty := ⟨p,hp⟩
  rw [select, dite_eq_left hn]
  exact energy_unique (energy_min _ _ hn).choose_spec.1 hp
    (energy_min _ _ hn).choose_spec.2 hmin

/-- A winning candidate is determined by a fixed rule on at most
card I columns. It is harmless to pad the selected set to exactly card I. -/
theorem witness [Fintype J] (A : J → I → ℝ) (b : ℝ)
    (hd : Fintype.card I ≤ Fintype.card J) (hne : (feasible A b).Nonempty) :
    ∃ T : Finset J, T.card = Fintype.card I ∧
       select (fun j : T => A j) b ∈ feasible A b := by
  classical
  obtain ⟨p, hp, hmin⟩ := energy_min A b hne
  let F : Option J → Set (I → ℝ) :=
    fun j => Option.elim j {x | x ∈ distSet I ∧ energy x < energy p}
      (fun j => {x | avg x (A j) ≤ b})
  have hcard : Module.finrank ℝ (I → ℝ) + 1 ≤ (univ : Finset (Option J)).card := by
    simpa [Module.finrank_pi] using hd
  have hc : ∀ i ∈ (univ : Finset (Option J)), Convex ℝ (F i) := by
    intro i _
    cases i with
    | none => exact (convex_dist I).inter (convex_energy _)
    | some j => exact convex_test (A j) b
  have hempty : ¬ (⋂ i ∈ (univ : Finset (Option J)), F i).Nonempty := by
    rintro ⟨q,hq⟩
    have hh := Set.mem_iInter₂.mp hq
    have hq0 : q ∈ distSet I ∧ energy q < energy p := hh none (mem_univ _)
    have hq' : q ∈ feasible A b := ⟨hq0.1, fun j => hh (some j) (mem_univ _)⟩
    exact hq0.2.not_ge (hmin hq')
  have hf := mt (Convex.helly_theorem hcard hc) hempty
  push Not at hf
  obtain ⟨U, _, hu, hbad⟩ := hf
  have hbad' : ¬ (⋂ i ∈ U, F i).Nonempty := by rw [hbad]; simp
  have hn : none ∈ U := by
    by_contra hn
    apply hbad'
    refine ⟨p, Set.mem_iInter₂.mpr ?_⟩
    rintro (_|j) hj
    · exact False.elim (hn hj)
    exact hp.2 j
  let T := U.eraseNone
  have hT : T.card = Fintype.card I := by
    rw [Module.finrank_pi] at hu
    rw [Finset.card_eraseNone_eq_card_erase, card_erase_of_mem hn, hu]
    omega
  let B : T → I → ℝ := fun j => A j
  have hp' : p ∈ feasible B b := ⟨hp.1, fun j => hp.2 _⟩
  have hmin' : IsMinOn energy (feasible B b) p := by
    intro q hq
    change energy p ≤ energy q
    by_contra! h
    apply hbad'
    refine ⟨q, Set.mem_iInter₂.mpr ?_⟩
    rintro (_|j) hj
    · exact And.intro hq.1 h
    exact hq.2 ⟨j,mem_eraseNone.mpr hj⟩
  exact ⟨T, hT, (select_eq hp' hmin').symm ▸ hp⟩

end Lemmata.RelativeNash.Certificate
