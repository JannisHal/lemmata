module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Completion

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Fixed-size comparisons and random comparison pools in the branching argument.
No events on different supports are required to be independent.
-/

namespace BranchingLayer
open Finset BranchingSpread BranchingCompletion
noncomputable section

def bin (g : ℕ) (p : ℝ) (j : ℕ) := p^j * (1-p)^(g-j) * (g.choose j : ℝ)

lemma bin_nonneg (g : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (j : ℕ) :
    0 ≤ bin g p j :=
  mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
    (Nat.cast_nonneg _)

lemma bin_ratio (g : ℕ) (p : ℝ) (j : ℕ) (hj : j < g) :
    bin g p (j+1) * (j+1) * (1-p) = bin g p j * (g-j : ℝ) * p := by
  unfold bin
  have h : (g.choose (j+1) : ℝ) * (j+1) = g.choose j * ((g:ℝ)-j) := by
    have hu := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq g j)
    simpa [Nat.cast_mul,Nat.cast_sub hj.le] using hu
  rw [pow_succ p j, show (1-p)^(g-j) = (1-p)^(g-(j+1))*(1-p) by
    rw [← pow_succ, show g-(j+1)+1 = g-j by omega]]
  linarith [congrArg (fun x => p^j*p*(1-p)^(g-(j+1))*(1-p)*x) h]

lemma bin_peak {g s : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hps : (g:ℝ)*p = s) (hs : s ≤ g) {j : ℕ} (hj : j ≤ g) :
    bin g p j ≤ bin g p s := by
  have hstep : ∀ i, i < g →
      (i < s → bin g p i ≤ bin g p (i+1)) ∧
      (s ≤ i → bin g p (i+1) ≤ bin g p i) := by
    intro i hi
    have hfac : 0 < ((i:ℝ)+1)*(1-p) :=
      mul_pos (by positivity) (sub_pos.mpr hp')
    have he := bin_ratio g p i hi
    have hn := bin_nonneg g hp hp'.le i
    constructor
    · intro his
      have hle : (i:ℝ)+1 ≤ s := by exact_mod_cast (show i+1 ≤ s from his)
      have hc : ((i:ℝ)+1)*(1-p) ≤ (g-i : ℝ)*p := by linarith
      apply le_of_mul_le_mul_right _ hfac
      linarith [mul_le_mul_of_nonneg_left hc hn]
    · intro hsi
      have hle : (s:ℝ) ≤ i := by exact_mod_cast hsi
      have hc : (g-i : ℝ)*p ≤ ((i:ℝ)+1)*(1-p) := by linarith
      apply le_of_mul_le_mul_right _ hfac
      linarith [mul_le_mul_of_nonneg_left hc hn]
  rcases le_total s j with hsj | hjs
  · induction j, hsj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hl ih =>
      exact ((hstep j hj).2 hl).trans (ih (by omega))
  · suffices h : ∀ i, i ≤ s → j ≤ i → bin g p j ≤ bin g p i from h s le_rfl hjs
    intro i hi hji
    induction i, hji using Nat.le_induction with
    | base => exact le_rfl
    | succ i hl ih =>
      exact (ih (by omega)).trans ((hstep i (by omega)).1 hi)

theorem bin_mode {g s : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hps : (g:ℝ)*p = s) (hs : s ≤ g) : 1 ≤ ((g:ℝ)+1)*bin g p s := by
  have h : (∑ j ∈ range (g+1), bin g p j) = 1 := by
    unfold bin
    rw [← add_pow, add_sub_cancel, one_pow]
  have hh := sum_le_sum (s := range (g+1)) (fun j hj =>
    bin_peak hp hp' hps hs (Nat.le_of_lt_succ (mem_range.mp hj)))
  simpa only [h, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one] using hh

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread BranchingCompletion
noncomputable section
variable {V : Type} [DecidableEq V] {G C : Finset V} {s a b : ℕ}
  {p : ℝ} {f g : Finset V → ℝ}

def layer (G : Finset V) (s : ℕ) (f : Finset V → ℝ) :=
    (∑ S ∈ G.powersetCard s, f S) / G.card.choose s

omit [DecidableEq V] in
lemma layer_mono (h : ∀ S ∈ G.powersetCard s, f S ≤ g S) :
    layer G s f ≤ layer G s g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

omit [DecidableEq V] in
lemma layer_const (hs : s ≤ G.card) (c : ℝ) : layer G s (fun _ => c) = c := by
  have h : 0 < (G.card.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  rw [layer,sum_const,card_powersetCard,nsmul_eq_mul]
  field_simp

omit [DecidableEq V] in
lemma layer_nonneg (hf : ∀ S ⊆ G, 0 ≤ f S) : 0 ≤ layer G s f :=
  div_nonneg (sum_nonneg (fun _ h => hf _ (mem_powersetCard.mp h).1)) (by positivity)

omit [DecidableEq V] in
lemma layer_sum {ι : Type} (G : Finset V) (s : ℕ)
    (F : Finset ι) (f : ι → Finset V → ℝ) :
    layer G s (fun W => ∑ i ∈ F, f i W) = ∑ i ∈ F, layer G s (f i) := by
  unfold layer
  rw [sum_comm,sum_div]

omit [DecidableEq V] in
lemma layer_add (G : Finset V) (s : ℕ) (f g : Finset V → ℝ) :
    layer G s (fun W => f W + g W) = layer G s f + layer G s g := by
  unfold layer
  rw [sum_add_distrib,add_div]

lemma decompose (G : Finset V) (p : ℝ) (f : Finset V → ℝ) :
    ber G p f = ∑ j ∈ range (G.card+1), bin G.card p j * layer G j f := by
  rw [ber,sum_powerset]
  apply sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  have hpos : 0 < (G.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hle
  rw [bin,layer, sum_div,mul_sum]
  apply sum_congr rfl
  intro S hs
  obtain ⟨hsg,hsj⟩ := mem_powersetCard.mp hs
  rw [weight,card_sdiff_of_subset hsg,hsj]
  field_simp

lemma layer_mode (hp : 0 ≤ p) (hp' : p < 1) (hps : (G.card : ℝ)*p = s)
    (hs : s ≤ G.card) (hf : ∀ S ⊆ G, 0 ≤ f S) :
    layer G s f ≤ (G.card + 1:ℝ) * ber G p f := by
  have hle : bin G.card p s * layer G s f ≤ ber G p f := by
    rw [decompose]
    exact single_le_sum (f := fun j => bin G.card p j * layer G j f)
      (fun j _ => mul_nonneg (bin_nonneg _ hp hp'.le j) (layer_nonneg hf))
      (mem_range.mpr (Nat.lt_succ_of_le hs))
  linarith [mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ G.card + 1 by positivity),
    mul_le_mul_of_nonneg_right (bin_mode hp hp' hps hs) (layer_nonneg (s := s) hf)]

lemma flags (G : Finset V) (hab : a ≤ b) (P : Finset V → Finset V → ℝ) :
    (∑ F ∈ G.powersetCard b, ∑ C ∈ F.powersetCard a, P F C) =
    ∑ C ∈ G.powersetCard a, ∑ X ∈ (G \ C).powersetCard (b-a), P (C ∪ X) C := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨p.2, p.1 \ p.2⟩)
    (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨F,C⟩ h
    obtain ⟨hf,hc⟩ := mem_sigma.mp h
    obtain ⟨hfg,hfb⟩ := mem_powersetCard.mp hf
    obtain ⟨hcf,hca⟩ := mem_powersetCard.mp hc
    simp only at hfg hfb hcf hca
    have hsub : F \ C ⊆ G \ C := fun x hx =>
      mem_sdiff.mpr ⟨hfg (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hcf.trans hfg,hca⟩,
      mem_powersetCard.mpr ⟨hsub, by simp [card_sdiff_of_subset hcf, hfb, hca]⟩⟩
  · rintro ⟨C,X⟩ h
    obtain ⟨hc,hx⟩ := mem_sigma.mp h
    obtain ⟨hcg,hca⟩ := mem_powersetCard.mp hc
    obtain ⟨hxg,hxb⟩ := mem_powersetCard.mp hx
    simp only at hcg hca hxg hxb
    obtain ⟨hxg,hdis⟩ := subset_sdiff.mp hxg
    have hcard : (C ∪ X).card = b := by
      rw [card_union_of_disjoint hdis.symm, hca,hxb,Nat.add_sub_of_le hab]
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨union_subset hcg hxg,hcard⟩,
       mem_powersetCard.mpr ⟨subset_union_left,hca⟩⟩
  · rintro ⟨F,C⟩ h
    have hcf : C ⊆ F := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    simp [union_sdiff_of_subset hcf]
  · rintro ⟨C,X⟩ h
    have hxc : X ⊆ G \ C := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    have heq : (C ∪ X) \ C = X := by
      ext i
      by_cases hi : i ∈ X
      · have hn := (mem_sdiff.mp (hxc hi)).2
        simp [hi,hn]
      · simp [hi]
    simp [heq]
  · rintro ⟨F,C⟩ h
    have hcf : C ⊆ F := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    simp [union_sdiff_of_subset hcf]

theorem nested_average (G : Finset V) (hab : a ≤ b) (P : Finset V → Finset V → ℝ) :
    layer G b (fun F => layer F a (P F)) =
    layer G a (fun C => layer (G \ C) (b-a) (fun X => P (C ∪ X) C)) := by
  have h₁ : ∀ F ∈ G.powersetCard b,
      layer F a (P F) = (∑ C ∈ F.powersetCard a, P F C) / b.choose a := by
    intro F hf
    rw [layer,(mem_powersetCard.mp hf).2]
  have h₂ : ∀ C ∈ G.powersetCard a,
      layer (G \ C) (b-a) (fun X => P (C ∪ X) C) =
        (∑ X ∈ (G \ C).powersetCard (b-a), P (C ∪ X) C) / (G.card-a).choose (b-a) := by
    intro C hc
    obtain ⟨hcg,hca⟩ := mem_powersetCard.mp hc
    rw [layer, card_sdiff_of_subset hcg,hca]
  conv => lhs; rw [layer, sum_congr rfl h₁,← sum_div,div_div]
  conv => rhs; rw [layer, sum_congr rfl h₂,← sum_div,div_div]
  rw [flags G hab P]
  have hid := Nat.choose_mul (n := G.card) hab
  rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm (b.choose a),
    mul_comm ((G.card-a).choose (b-a)), hid]

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread BranchingCompletion
noncomputable section
variable {V : Type} [DecidableEq V] {G C D H N : Finset V} {s a b : ℕ}
  {B : Finset (Finset V)} {p β : ℝ} {f g : Finset V → ℝ}

lemma half_weight (h : H ⊆ G) : weight G (1/2) H = (1/2 : ℝ)^G.card := by
  rw [weight, show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add, add_comm,
    card_sdiff_add_card_eq_card h]

lemma half_total (G : Finset V) (f : Finset V → ℝ) :
    ber G (1/2) f = (1/2:ℝ)^G.card * ∑ W ∈ G.powerset, f W := by
  rw [ber,mul_sum]
  apply sum_congr rfl
  intro W hW
  rw [half_weight (mem_powerset.mp hW)]

lemma half_complement (G : Finset V) (f : Finset V → ℝ) :
    ber G (1/2) (fun W => f (G \ W)) = ber G (1/2) f := by
  rw [half_total, half_total]
  congr 1
  refine sum_bij' (fun W _ => G \ W) (fun W _ => G \ W) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact fun _ _ => rfl

lemma project (hH : H ⊆ N) (f : Finset V → ℝ) :
    ber N (1/2) (fun W => f (H \ W)) = ber H (1/2) f := by
  suffices he : ∀ E : Finset V, Disjoint E H →
      ber (E ∪ H) (1/2) (fun W => f (H \ W)) = ber H (1/2) f by
    simpa only [sdiff_union_of_subset hH] using he (N \ H) disjoint_sdiff.symm
  intro E
  induction E using Finset.induction_on with
  | empty => intro _; simpa using half_complement H f
  | @insert v E hv ih =>
    intro hdis
    obtain ⟨hvn,hdis'⟩ := disjoint_insert_left.mp hdis
    have hdiff : ∀ W, H \ insert v W = H \ W := by
      intro W
      ext i
      by_cases h : i = v <;> simp [h,hvn]
    rw [insert_union,ber_insert (by simp [hv,hvn])]
    simp_rw [hdiff]
    rw [ih hdis']
    ring

lemma bern_increasing (hf : ∀ X Y, X ⊆ Y → f X ≤ f Y) (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    ber G p f ≤ ber G (1/2) f := by
  have h := rate_mono (G := G) (fun X => -1 * f X)
    (fun X Y h => by linarith [hf X Y h]) hp hp' (by norm_num)
  rw [ber_scale,ber_scale] at h
  linarith

lemma fails_mono (B : Finset (Finset V)) (D C X Y : Finset V)
    (h : C ∪ D ∪ X ⊆ C ∪ D ∪ Y) : fails B D C Y ≤ fails B D C X := by
  unfold fails
  split
  · split <;> norm_num
  next hn =>
    rw [ite_eq_right]
    rintro ⟨S,hs,hl,hu⟩
    exact hn ⟨S,hs,hl,hu.trans h⟩

lemma half_witness (hg : H ⊆ N) (B : Finset (Finset V)) (D C : Finset V) :
    ber H (1/2) (fun X => fails B D C (N \ (C ∪ X))) ≤ ber N (1/2) (fails B D C) := by
  rw [← project hg]
  apply ber_mono (by norm_num) (by norm_num)
  intro W hw
  apply fails_mono
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact mem_union_left _ h
  · by_cases hc : i ∈ C
    · exact mem_union_left _ (mem_union_left _ hc)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw h,by simp [hc,h]⟩)

theorem uniform_witness (hg : H ⊆ N) (hs : 2*s ≤ H.card) (hH : 0 < H.card)
    (hw : ber N (1/2) (fails B D C) ≤ β) :
    layer H s (fun X => fails B D C (N \ (C ∪ X))) ≤ (H.card+1:ℝ) * β := by
  let p := s/(H.card:ℝ)
  have hh : 0 < (H.card:ℝ) := by exact_mod_cast hH
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1/2 := by
    rw [show p = s/(H.card:ℝ) from rfl, div_le_iff₀ hh]
    have h : 2*(s:ℝ) ≤ H.card := by exact_mod_cast hs
    linarith
  have hps : (H.card:ℝ)*p = s := by unfold p; field_simp
  refine (layer_mode hp (by linarith : p < 1) hps (by omega) ?_).trans ?_
  · intro X _
    unfold fails
    split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (bern_increasing ?_ hp hp').trans ((half_witness hg B D C).trans hw)
  intro X Y hxy
  apply fails_mono
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact mem_union_left _ h
  · obtain ⟨hin,hout⟩ := mem_sdiff.mp h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hin,fun h =>
      hout (union_subset_union (Subset.refl C) hxy h)⟩)

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread BranchingCompletion
noncomputable section
variable {V : Type} [DecidableEq V] {G C D H N : Finset V} {s a b : ℕ}
  {B : Finset (Finset V)} {p β γ : ℝ}

def event (B : Finset (Finset V)) (S : Finset V) : ℝ := if S ∈ B then 1 else 0

def restrict (G : Finset V) (B : Finset (Finset V)) := G.powerset.filter (fun S => S ∈ B)

lemma event_mass (G : Finset V) (B : Finset (Finset V)) (p : ℝ) :
    ber G p (event B) = mass G p (restrict G B) ∅ := by
  rw [mass,hits,restrict,sum_filter,ber]
  apply sum_congr rfl
  intro W _
  simp [event]

lemma bin_sum (g : ℕ) (p : ℝ) :
    ∑ j ∈ range (g+1), bin g p j = 1 := by
  unfold bin
  rw [← add_pow, add_sub_cancel, one_pow]

lemma coin_le_layer (G : Finset V) (hs : s ≤ G.card) (hB : ∀ S ∈ B, S.card = s) :
    ber G (1/2) (event B) ≤ layer G s (event B) := by
  have he : s ∈ range (G.card+1) := mem_range.mpr (Nat.lt_succ_of_le hs)
  have hle : bin G.card (1/2) s ≤ 1 := by
    conv => rhs; rw [← bin_sum G.card (1/2)]
    exact single_le_sum (f := bin G.card (1/2))
      (fun j _ => bin_nonneg _ (by norm_num) (by norm_num) j) he
  rw [decompose, sum_eq_single_of_mem s he]
  · exact mul_le_of_le_one_left
      (layer_nonneg (by intro S _; unfold event; split <;> norm_num)) hle
  · intro j _ hjs
    have hz : ∀ S ∈ G.powersetCard j, event B S = 0 := by
      intro S hS
      exact ite_eq_right (fun hsB => hjs ((mem_powersetCard.mp hS).2.symm.trans (hB S hsB)))
    rw [layer,sum_eq_zero hz,zero_div,mul_zero]

theorem small_support (hB : ∀ S ∈ B, S.card = s)
    (hs : s ≤ b) (hb : b ≤ G.card)
    (hp : 0 ≤ p) (hp' : p < 1) (hps : (G.card : ℝ)*p = s)
    (hsmall : ber G p (event B) ≤ γ) :
    layer G b (fun F => ber F (1/2) (event B)) ≤ (G.card + 1:ℝ) * γ := by
  have hle : ∀ F ∈ G.powersetCard b, ber F (1/2) (event B) ≤ layer F s (event B) := by
    intro F hF
    exact coin_le_layer F (hs.trans (mem_powersetCard.mp hF).2.ge) hB
  refine (layer_mono hle).trans ?_
  rw [nested_average G hs (fun _ C => event B C)]
  refine le_trans ?_ ((layer_mode hp hp' hps (hs.trans hb)
     (f := event B) (by intro S _; unfold event; split <;> norm_num)).trans
       (mul_le_mul_of_nonneg_left hsmall (by positivity)))
  apply layer_mono
  intro C hc
  obtain ⟨hcg,hcs⟩ := mem_powersetCard.mp hc
  have hbc : b-s ≤ (G \ C).card := by rw [card_sdiff_of_subset hcg,hcs]; omega
  rw [layer_const hbc]

def risk (N : Finset V) (B : Finset (Finset V)) (D : Finset V) (β : ℝ)
    (C : Finset V) : ℝ :=
  if β < ber N (1/2) (fails B D C) then 1 else 0

def riskScore (N : Finset V) (B : Finset (Finset V)) (D : Finset V) (a : ℕ)
    (F : Finset V) := layer F a (fun C => fails B D C (N \ F))

lemma riskScore_nn (N : Finset V) (B : Finset (Finset V)) (D : Finset V) (a : ℕ)
    (F : Finset V) : 0 ≤ riskScore N B D a F := by
  apply layer_nonneg
  intro X _
  unfold fails
  split <;> norm_num

lemma risk_of_good {B' : Finset (Finset V)} {Q : Finset V → Prop}
    (hsub : B' ⊆ B) (hgood : ∀ C ∈ G.powersetCard a, Q C → ber N (1/2) (fails B' D C) ≤ β)
    (C : Finset V) (hc : C ∈ G.powersetCard a) :
    risk N B D β C ≤ cost Q C := by
  classical
  have hle : ber N (1/2) (fails B D C) ≤ ber N (1/2) (fails B' D C) := by
    apply ber_mono (by norm_num) (by norm_num)
    intro W _
    unfold fails
    split
    · split <;> norm_num
    next hn =>
      rw [ite_eq_right]
      rintro ⟨S,hs,hl,hu⟩
      exact hn ⟨S,hsub hs,hl,hu⟩
  by_cases hq : Q C
  · rw [risk,cost,ite_eq_right (not_lt.mpr (hle.trans (hgood C hc hq))),ite_eq_left hq]
  · simp [cost,hq]
    unfold risk
    split <;> norm_num

theorem mean_risk (hg : G ⊆ N) (ha : a < b) (hb : 2*b ≤ G.card)
    (hβ : 0 ≤ β) (B : Finset (Finset V)) (D : Finset V) :
    layer G b (riskScore N B D a) ≤
      layer G a (risk N B D β) + (N.card+1:ℝ)*β := by
  unfold riskScore
  rw [nested_average G ha.le (fun F C => fails B D C (N \ F))]
  have hag : a ≤ G.card := by omega
  conv => rhs; rhs; rw [← layer_const hag ((N.card+1:ℝ)*β)]
  rw [← layer_add]
  apply layer_mono
  intro C hc
  obtain ⟨hcg,hca⟩ := mem_powersetCard.mp hc
  have hcard : (G \ C).card = G.card-a := by rw [card_sdiff_of_subset hcg,hca]
  unfold risk
  split
  · have hle : ∀ X ∈ (G \ C).powersetCard (b-a), fails B D C (N \ (C ∪ X)) ≤ 1 := by
      intro X _
      unfold fails
      split <;> norm_num
    refine (layer_mono hle).trans ?_
    rw [layer_const (show b-a ≤ (G \ C).card by omega)]
    exact le_add_of_nonneg_right (by positivity)
  next hl =>
    rw [zero_add]
    have hsub : G \ C ⊆ N := sdiff_subset.trans hg
    refine (uniform_witness hsub (show 2*(b-a) ≤ (G \ C).card by omega)
        (by omega) (le_of_not_gt hl)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add (by exact_mod_cast card_le_card hsub) le_rfl) hβ

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread BranchingCompletion
noncomputable section
variable {V : Type} [DecidableEq V] {G N : Finset V} {s a b r K : ℕ}
  {f g : Finset V → ℝ} {p β γ δ ν Λ : ℝ}

omit [DecidableEq V] in
lemma layer_scale (G : Finset V) (s : ℕ) (k : ℝ) (f : Finset V → ℝ) :
    layer G s (fun F => k * f F) = k * layer G s f := by
  rw [layer,layer,← mul_sum,mul_div_assoc]

omit [DecidableEq V] in
lemma below_mean (G : Finset V) (hs : s ≤ G.card) (f : Finset V → ℝ) :
    ∃ F ∈ G.powersetCard s, f F ≤ layer G s f := by
  obtain ⟨F,hF,hmin⟩ := exists_min_image _ f (powersetCard_nonempty.mpr hs)
  exact ⟨F,hF,(layer_const hs (f F)).ge.trans (layer_mono hmin)⟩

omit [DecidableEq V] in
lemma common_pool (hb : b ≤ G.card)
    (hν : 0 < ν) (hΛ : 0 < Λ) (hf : ∀ F, 0 ≤ f F) (hg : ∀ F, 0 ≤ g F)
    (h₁ : layer G b f ≤ ν/2) (h₂ : layer G b g ≤ Λ) :
    ∃ F ∈ G.powersetCard b, f F ≤ ν ∧ g F ≤ 2*Λ := by
  obtain ⟨F,hF,hle⟩ := below_mean G hb (fun F => 2*Λ*f F + ν*g F)
  rw [layer_add,layer_scale,layer_scale] at hle
  have h : 2*Λ*f F + ν*g F ≤ 2*Λ*ν := by
    linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*Λ),
      mul_le_mul_of_nonneg_left h₂ hν.le]
  refine ⟨F,hF,?_,?_⟩
  · exact le_of_mul_le_mul_left ((le_add_of_nonneg_right (mul_nonneg hν.le (hg F))).trans h)
      (by positivity)
  · apply le_of_mul_le_mul_left _ hν
    linarith [mul_nonneg (show 0 ≤ 2*Λ by positivity) (hf F)]

def omitLabel (B : Finset (Finset V)) (z : V) := B.filter (fun S => z ∉ S)

def critical (bank : Finset (Finset V)) (z : V) : Prop := ∀ D ∈ bank, z ∈ D

open scoped Classical

def unprotectedMass (B bank : Finset (Finset V)) (z : V) (F : Finset V) :=
  if critical bank z then ber F (1/2) (event (omitLabel B z)) else 0

lemma unprotected_nn (B bank : Finset (Finset V)) (z : V) (F : Finset V) :
    0 ≤ unprotectedMass B bank z F := by
  unfold unprotectedMass
  split
  · apply ber_nonneg (by norm_num) (by norm_num)
    intro S _
    unfold event
    split <;> norm_num
  · exact le_rfl

theorem choose_pool (B bank : Fin r → Finset (Finset V)) (hg : G ⊆ N)
    (ha : a < b) (hs : s ≤ b) (hb : 2*b ≤ G.card)
    (hp : 0 ≤ p) (hp' : p < 1) (hps : (G.card : ℝ)*p = s)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hν : 0 < ν) (hΛ : 0 < Λ)
    (hrows : ∀ j, ∀ S ∈ B j, S.card = s)
    (hsize : ∀ j, (bank j).card ≤ K)
    (hsmall : ∀ j, ∀ z ∈ G, critical (bank j) z →
      ber G p (event (omitLabel (B j) z)) ≤ γ)
    (hrisk : ∀ j, ∀ D ∈ bank j, layer G a (risk N (B j) D β) ≤ δ)
    (h₁ : (r:ℝ)*(G.card*((G.card+1:ℝ)*γ)) ≤ ν/2)
    (h₂ : (r:ℝ)*(K*(δ+(N.card+1:ℝ)*β)) ≤ Λ) :
    ∃ F ∈ G.powersetCard b,
      (∀ j, ∀ z ∈ G, critical (bank j) z → ber F (1/2) (event (omitLabel (B j) z)) ≤ ν) ∧
      (∑ j, ∑ D ∈ bank j, riskScore N (B j) D a F) ≤ 2*Λ := by
  let U := fun F => ∑ j, ∑ z ∈ G, unprotectedMass (B j) (bank j) z F
  let R := fun F => ∑ j, ∑ D ∈ bank j, riskScore N (B j) D a F
  have hbg : b ≤ G.card := by omega
  have hu : ∀ F, 0 ≤ U F :=
    fun _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => unprotected_nn _ _ _ _))
  have hr : ∀ F, 0 ≤ R F :=
    fun _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => riskScore_nn _ _ _ _ _))
  have hu' : layer G b U ≤ ν/2 := by
    unfold U
    rw [layer_sum (f := fun j F => ∑ z ∈ G, unprotectedMass (B j) (bank j) z F)]
    have hbound : ∀ j : Fin r, ∀ z ∈ G, layer G b (unprotectedMass (B j) (bank j) z) ≤
        (G.card+1:ℝ)*γ := by
      intro j z hz
      unfold unprotectedMass
      by_cases hc : critical (bank j) z
      · simp only [hc,ite_true]
        exact small_support (fun S h => hrows j S (mem_filter.mp h).1) hs hbg hp hp'
          hps (hsmall j z hz hc)
      · simp only [hc,ite_false,layer_const hbg]
        positivity
    simp_rw [layer_sum G b G (fun z F => unprotectedMass _ _ z F)]
    refine (sum_le_sum (fun j _ => sum_le_sum (hbound j))).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h₁
  have hr' : layer G b R ≤ Λ := by
    unfold R
    rw [layer_sum (f := fun j F => ∑ D ∈ bank j, riskScore N (B j) D a F)]
    have hbound : ∀ j : Fin r,
        layer G b (fun F => ∑ D ∈ bank j, riskScore N (B j) D a F) ≤
             K*(δ+(N.card+1:ℝ)*β) := by
      intro j
      rw [layer_sum (f := fun D F => riskScore N (B j) D a F)]
      refine (sum_le_sum (fun D hD =>
        (mean_risk hg ha hb hβ (B j) D).trans
          (add_le_add (hrisk j D hD) le_rfl))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize j) (by positivity)
    refine (sum_le_sum (fun j _ => hbound j)).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h₂
  obtain ⟨F,hF,hU,hR⟩ := common_pool hbg hν hΛ hu hr hu' hr'
  refine ⟨F,hF,?_,hR⟩
  intro j z hz hc
  have h := single_le_sum (f := fun i => ∑ u ∈ G, unprotectedMass (B i) (bank i) u F)
      (fun _ _ => sum_nonneg (fun _ _ => unprotected_nn _ _ _ _)) (mem_univ j)
  have h' := single_le_sum (f := fun u => unprotectedMass (B j) (bank j) u F)
      (fun _ _ => unprotected_nn _ _ _ _) hz
  simpa only [unprotectedMass,hc,ite_true] using (h'.trans h).trans hU

end
end BranchingLayer

end Lemmata.SpanningTreeXcLowerBound
