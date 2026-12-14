module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Layer

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Section 2 of the branching argument. This check uses an equivalent maximality
argument. A new stored set avoids one label still common to the current list.
Only the first set can create new common labels. The comparison ground is the
set of labels below the incidence threshold for the chosen lists.
-/

namespace BranchingPrune
open Finset BranchingLayer BranchingSpread BranchingCompletion
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {N H G : Finset V}
variable {r K Δ M : ℕ}

abbrev Bank (V : Type) (r : ℕ) := Fin r → Finset (Finset V)

def common (N : Finset V) (F : Finset (Finset V)) := N.filter (critical F)
def labels (F : Finset (Finset V)) := F.biUnion id
def users (W : Bank V r) (v : V) := univ.filter (fun j => v ∈ labels (W j))
def pool (H : Finset V) (Δ : ℕ) (W : Bank V r) :=
  H.filter (fun v => (users W v).card ≤ Δ)

def Fits (N : Finset V) (K : ℕ) (F : Finset (Finset V)) : Prop :=
  F = ∅ ∨ F.card + (common N F).card ≤ K+1

omit [DecidableEq V] in
lemma fits_card {F : Finset (Finset V)} (h : Fits N K F) : F.card ≤ K+1 := by
  rcases h with rfl | h
  · simp
  · omega

lemma fits_new {F : Finset (Finset V)} {z : V} {D : Finset V}
    (h : Fits N K F) (hz : z ∈ N) (hc : critical F z)
    (ha : z ∉ D) (hd : D.card ≤ K) : Fits N K (insert D F) := by
  have hn : D ∉ F := fun hD => ha (hc D hD)
  right
  rw [card_insert_of_notMem hn]
  rcases h with rfl | h'
  · have hsub : common N (insert D ∅) ⊆ D :=
      fun v hv => (mem_filter.mp hv).2 D (mem_insert_self _ _)
    have hcard := card_le_card hsub
    rw [card_empty]
    omega
  · have hsub : common N (insert D F) ⊆ (common N F).erase z := by
      intro v hv
      obtain ⟨hvn,hv'⟩ := mem_filter.mp hv
      have hvd := hv' D (mem_insert_self _ _)
      exact mem_erase.mpr ⟨(by intro he; exact ha (he ▸ hvd)),
        mem_filter.mpr ⟨hvn,fun E hE => hv' E (mem_insert_of_mem hE)⟩⟩
    have hlt := card_lt_card (erase_ssubset (show z ∈ common N F from mem_filter.mpr ⟨hz,hc⟩))
    have hle := card_le_card hsub
    omega

lemma pool_anti {W W' : Bank V r} (hle : ∀ j, W j ⊆ W' j) :
    pool H Δ W' ⊆ pool H Δ W := by
  intro v hv
  obtain ⟨hH,hcard⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hH,le_trans (card_le_card ?_) hcard⟩
  intro j hj
  obtain ⟨hu,hj'⟩ := mem_filter.mp hj
  obtain ⟨D,hD,hd⟩ := mem_biUnion.mp hj'
  exact mem_filter.mpr ⟨hu,mem_biUnion.mpr ⟨D,hle j hD,hd⟩⟩

lemma labels_bound {F : Finset (Finset V)} (h : Fits N K F) (hs : ∀ D ∈ F, D.card ≤ K) :
    (labels F).card ≤ (K+1)*K := by
  have hle : (labels F).card ≤ ∑ D ∈ F, D.card := card_biUnion_le
  refine (hle.trans (sum_le_sum hs)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (fits_card h)

lemma removed_bound (H : Finset V) (Δ : ℕ) (W : Bank V r)
    (hfit : ∀ j, Fits N K (W j)) (hs : ∀ j, ∀ D ∈ W j, D.card ≤ K) :
    (H.card-(pool H Δ W).card)*(Δ+1) ≤ r*((K+1)*K) := by
  let R := H \ pool H Δ W
  have hR : R.card = H.card-(pool H Δ W).card := card_sdiff_of_subset (filter_subset _ H)
  have hlo : ∀ v ∈ R, Δ+1 ≤ (users W v).card := by
    intro v hv
    obtain ⟨h,hv'⟩ := mem_sdiff.mp hv
    exact Nat.lt_of_not_ge (fun hc => hv' (mem_filter.mpr ⟨h,hc⟩))
  rw [← hR, ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum hlo).trans ?_
  unfold users
  simp_rw [card_filter]
  rw [sum_comm]
  have huser : ∀ j : Fin r, ∀ _h : j ∈ univ,
      (∑ v ∈ R, if v ∈ labels (W j) then (1:ℕ) else 0) ≤ (K+1)*K := by
    intro j _
    rw [← card_filter,filter_mem_eq_inter]
    exact (card_le_card inter_subset_right).trans (labels_bound (hfit j) (hs j))
  refine (sum_le_sum huser).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end
end BranchingPrune

namespace BranchingPrune
open Finset BranchingLayer BranchingSpread BranchingCompletion
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {N H G : Finset V}
variable {r K Δ M : ℕ}

structure Valid (N H : Finset V) (K Δ : ℕ)
    (ok : Finset V → Fin r → Finset V → Prop) (W : Bank V r) : Prop where
  fits : ∀ j, Fits N K (W j)
  size : ∀ j, ∀ D ∈ W j, D.card ≤ K
  good : ∀ j, ∀ D ∈ W j, ok (pool H Δ W) j D

theorem prune [Fintype V] (hhn : H ⊆ N) (hcap : r*((K+1)*K) ≤ M*(Δ+1))
    (ok : Finset V → Fin r → Finset V → Prop) (need : Finset V → Fin r → V → Prop)
    (mono : ∀ G G' : Finset V, G' ⊆ G → ∀ j D, ok G j D → ok G' j D)
    (supply : ∀ G ⊆ H, H.card - G.card ≤ M → ∀ j, ∀ z ∈ G, need G j z →
      ∃ D, D.card ≤ K ∧ z ∉ D ∧ ok G j D) :
    ∃ G ⊆ H, H.card - G.card ≤ M ∧ ∃ W : Bank V r,
      (∀ j, (W j).card ≤ K+1) ∧
      (∀ j, (labels (W j)).card ≤ (K+1)*K) ∧
      (∀ z ∈ G, (users W z).card ≤ Δ) ∧
      (∀ j, ∀ D ∈ W j, ok G j D) ∧
      (∀ j, ∀ z ∈ G, critical (W j) z → ¬need G j z) := by
  let F := univ.filter (Valid N H K Δ ok)
  let size := fun W : Bank V r => ∑ j, (W j).card
  have hem : F.Nonempty := by
    refine ⟨(fun _ => ∅),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact ⟨fun _ => Or.inl rfl, by simp, by simp⟩
  obtain ⟨W,hW,hmax⟩ := exists_max_image F size hem
  have hvalid := (mem_filter.mp hW).2
  let G := pool H Δ W
  have hgh : G ⊆ H := filter_subset _ _
  have hrem : H.card - G.card ≤ M := by
    have hle := (removed_bound H Δ W hvalid.fits hvalid.size).trans hcap
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos _)
  refine ⟨G,hgh,hrem,W,fun j => fits_card (hvalid.fits j),
    fun j => labels_bound (hvalid.fits j) (hvalid.size j),fun _ hv => (mem_filter.mp hv).2,
    hvalid.good,?_⟩
  intro j z hz hc hneed
  obtain ⟨D,hd,hzd,hok⟩ := supply G hgh hrem j z hz hneed
  let W' := Function.update W j (insert D (W j))
  have hj : W' j = insert D (W j) := Function.update_self ..
  have hne : ∀ i, i ≠ j → W' i = W i := fun i hi => Function.update_of_ne hi _ _
  have hinc : ∀ i, W i ⊆ W' i := by
    intro i
    by_cases h : i = j
    · rw [h,hj]
      exact subset_insert _ _
    · rw [hne i h]
  have hsub : pool H Δ W' ⊆ G := pool_anti hinc
  have hde : D ∉ W j := fun hv => hzd (hc D hv)
  have hvalid' : Valid N H K Δ ok W' := by
    constructor
    · intro i
      by_cases h : i = j
      · rw [h,hj]
        exact fits_new (hvalid.fits j) (hhn (hgh hz)) hc hzd hd
      · rw [hne i h]
        exact hvalid.fits i
    · intro i E he
      by_cases h : i = j
      · rw [h,hj] at he
        rcases mem_insert.mp he with heq | he'
        · exact heq.symm ▸ hd
        · exact hvalid.size j E he'
      · rw [hne i h] at he
        exact hvalid.size i E he
    · intro i E he
      apply mono G _ hsub
      by_cases h : i = j
      · subst i
        rw [hj] at he
        rcases mem_insert.mp he with heq | he'
        · exact heq.symm ▸ hok
        · exact hvalid.good j E he'
      · rw [hne i h] at he
        exact hvalid.good i E he
  have hlt : size W < size W' := by
    apply sum_lt_sum (fun i _ => card_le_card (hinc i))
    refine ⟨j,mem_univ _,?_⟩
    rw [hj,card_insert_of_notMem hde]
    exact Nat.lt_succ_self _
  exact hlt.not_ge (hmax W' (mem_filter.mpr ⟨mem_univ _,hvalid'⟩))

end
end BranchingPrune

namespace BranchingPrune
open Finset BranchingLayer BranchingSpread BranchingCompletion
open scoped Classical
noncomputable section

lemma choose_ratio {h g a M : ℕ} (hg : g ≤ h) (hm : h-g ≤ M)
    (hsmall : 2*M*a ≤ h) : h.choose a ≤ 2*g.choose a := by
  by_cases hh : h = 0
  · have hg0 : g = 0 := by omega
    rw [hh,hg0]
    omega
  cases a with
  | zero => simp
  | succ a =>
    have hbound : ∀ i, g ≤ i → i ≤ h →
        i.choose (a+1) ≤ g.choose (a+1) + (i-g)*(h-1).choose a := by
      intro i hgi
      induction i, hgi using Nat.le_induction with
      | base => simp
      | succ i hgi ih =>
        intro hih
        rw [Nat.choose_succ_succ, Nat.succ_sub hgi, Nat.succ_mul, Nat.succ_eq_add_one a]
        have h₁ := ih (by omega)
        have h₂ := Nat.choose_le_choose a (show i ≤ h-1 by omega)
        omega
    have hterm : h.choose (a+1)*(a+1) = h*(h-1).choose a := by
      simpa using Nat.choose_mul (n := h) (k := a+1) (s := 1) (by omega)
    have h₁ := hbound h hg le_rfl
    have h₂ : 2*(h-g)*(a+1) ≤ h :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)).trans hsmall
    have h₃ : 2*((h-g)*(h-1).choose a) ≤ h.choose (a+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
      rw [hterm]
      nlinarith [Nat.mul_le_mul_right ((h-1).choose a) h₂]
    omega

variable {V : Type} [DecidableEq V] {N H G : Finset V}
variable {r K Δ M a b s : ℕ} {β ε γ ν Λ : ℝ}

def Absolute (N H : Finset V) (a : ℕ) (β ε : ℝ) (B : Bank V r)
    (G : Finset V) (j : Fin r) (D : Finset V) : Prop :=
  (∑ C ∈ G.powersetCard a, risk N (B j) D β C) ≤ H.card.choose a * (a*ε)

lemma absolute_mono (N H : Finset V) (a : ℕ) (β ε : ℝ) (B : Bank V r) :
    ∀ G G' : Finset V, G' ⊆ G → ∀ j D, Absolute N H a β ε B G j D → Absolute N H a β ε B G' j D := by
  intro G G' hsub j D h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (powersetCard_mono hsub) ?_) h
  intro C _ _
  unfold risk
  split <;> norm_num

lemma absolute_rate (B : Bank V r) (hgh : G ⊆ H) (hrem : H.card-G.card ≤ M)
    (hm : 2*M*a ≤ H.card) (hε : 0 ≤ ε) (ha : a ≤ G.card)
    (j : Fin r) (D : Finset V) (h : Absolute N H a β ε B G j D) :
    layer G a (risk N (B j) D β) ≤ 2*(a*ε) := by
  have hratio : (H.card.choose a : ℝ) ≤ 2 * G.card.choose a := by
    exact_mod_cast choose_ratio (card_le_card hgh) hrem hm
  rw [layer, div_le_iff₀ (show (0:ℝ) < G.card.choose a by exact_mod_cast Nat.choose_pos ha)]
  refine h.trans ?_
  linarith [mul_le_mul_of_nonneg_right hratio (show (0:ℝ) ≤ a*ε by positivity)]

/-- The numerical assumptions at one pool size for the support construction. -/
structure LocalParameters (n g s a K : ℕ) (ε γ β : ℝ) where
  t : ℝ
  z : ℝ
  σ : ℝ
  κ : ℝ
  A : ℝ
  T : ℕ
  X : ℕ
  tpos : 0 < t
  tlt : t < 1
  mul_t : (g : ℝ)*t = s
  zpos : 0 < z
  zle : z ≤ 1/2
  zsmall : 2*a*z ≤ 1/2
  reserve : t ≤ σ
  cap : (t/σ)^(K+1) < γ
  count : K + (-Real.log (γ/2))/(t*z^2) ≤ ((g-a : ℕ):ℝ)*ε
  σle : σ ≤ 1/κ
  decay : σ^(a+1) ≤ 1/κ*(t*(1-2*z))^a
  A1 : 1 ≤ A
  κ1 : 1 ≤ κ
  maxκ : κ ≤ A^T
  Tpos : 0 < T
  psmall : 128*A/κ ≤ 1
  rate : budget T X n * (128*A/κ) ≤ 1/2
  error : (n:ℝ)*(1/16)^X ≤ β

lemma supply (hN : G ⊆ N) (hH : G ⊆ H) (B : Bank V r) (j : Fin r) (v : V)
    (hp : LocalParameters N.card G.card s a K ε γ β)
    (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hneed : γ < ber G hp.t (event (omitLabel (B j) v))) :
    ∃ D, D.card ≤ K ∧ v ∉ D ∧ Absolute N H a β ε B G j D := by
  rw [event_mass] at hneed
  have hsub : restrict G (omitLabel (B j) v) ⊆ G.powerset := filter_subset _ _
  obtain ⟨D,hD,hk,⟨W,hW,hdw⟩,hcount,hgood⟩ := completion hsub hN hp.tpos hp.tlt.le
    hp.zpos hp.zle hp.zsmall hγ hp.reserve hp.cap hε hp.count hp.σle hp.decay hp.A1 hp.κ1
    hp.maxκ hp.Tpos hp.psmall hp.rate hneed.le
  have hva := (mem_filter.mp (mem_filter.mp hW).2).2
  refine ⟨D,hk,fun h => hva (hdw h),?_⟩
  have hB : restrict G (omitLabel (B j) v) ⊆ B j :=
    fun S hs => (mem_filter.mp (mem_filter.mp hs).2).1
  have hu := sum_le_sum (s := G.powersetCard a)
     (risk_of_good hB (fun C hc hgc => (hgood C hc hgc).2.trans hp.error))
  refine (hu.trans hcount).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_choose a (card_le_card hH)) (by positivity)

end
end BranchingPrune

namespace BranchingPrune
open Finset BranchingLayer BranchingSpread BranchingCompletion
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {N H G : Finset V}
variable {r a b s : ℕ}

/-- Numerical hypotheses only. They involve no family of rows, function,
tree, or choice of comparison pool. -/
structure Parameters (n h r s a b : ℕ) where
  K : ℕ
  Δ : ℕ
  M : ℕ
  γ : ℝ
  β : ℝ
  ε : ℝ
  ν : ℝ
  Λ : ℝ
  cap : r*((K+1)*K) ≤ M*(Δ+1)
  stable : 2*M*a ≤ h
  poolSize : 2*b + M ≤ h
  a_lt : a < b
  s_le : s ≤ b
  γpos : 0 < γ
  βnn : 0 ≤ β
  εnn : 0 ≤ ε
  νpos : 0 < ν
  Λpos : 0 < Λ
  small : (r:ℝ)*(n*((n+1:ℝ)*γ)) ≤ ν/2
  rare : (r:ℝ)*((K+1:ℝ)*(2*(a*ε)+(n+1:ℝ)*β)) ≤ Λ
  each : ∀ g ≤ h, h-g ≤ M → LocalParameters n g s a K ε γ β

/-- The first part of the selection argument, from arbitrary supports in
one layer all the way to a fixed F, stored sets, and an incidence bound.
Only the numerical budgets are hypotheses. -/
theorem prepare [Fintype V] (hhn : H ⊆ N) (B : Bank V r)
    (hrows : ∀ j, ∀ S ∈ B j, S.card = s)
    (p : Parameters N.card H.card r s a b) :
    ∃ F ⊆ H, F.card = b ∧ ∃ W : Bank V r,
      (∀ j, (labels (W j)).card ≤ (p.K+1)*p.K) ∧
      (∀ z ∈ F, (users W z).card ≤ p.Δ) ∧
      (∀ j, ∀ z ∈ F, critical (W j) z →
        ber F (1/2) (event (omitLabel (B j) z)) ≤ p.ν) ∧
      (∑ j, ∑ D ∈ W j, riskScore N (B j) D a F) ≤ 2*p.Λ := by
  let ok := Absolute N H a p.β p.ε B
  let need := fun (G : Finset V) j z =>
     p.γ < ber G (s/(G.card:ℝ)) (event (omitLabel (B j) z))
  have new : ∀ G ⊆ H, H.card-G.card ≤ p.M → ∀ j, ∀ z ∈ G, need G j z →
      ∃ D, D.card ≤ p.K ∧ z ∉ D ∧ ok G j D := by
    intro G hgh hm j z hz hn
    let u := p.each G.card (card_le_card hgh) hm
    have hpos : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr (show G.Nonempty from ⟨z,hz⟩)
    have he : u.t = s/(G.card:ℝ) := (eq_div_iff hpos.ne').mpr (by rw [mul_comm,u.mul_t])
    exact supply (hgh.trans hhn) hgh B j z u p.εnn p.γpos (by rw [he]; exact hn)
  obtain ⟨G,hgh,hm,W,hsize,hlabel,husers,hok,hsmall⟩ :=
    prune hhn p.cap ok need (absolute_mono N H a p.β p.ε B) new
  have hgn := hgh.trans hhn
  have hbg : 2*b ≤ G.card := by have := p.poolSize; omega
  have hag : a ≤ G.card := by have := p.a_lt; omega
  let u := p.each G.card (card_le_card hgh) hm
  have hrare : ∀ j, ∀ z ∈ G, critical (W j) z →
      ber G u.t (event (omitLabel (B j) z)) ≤ p.γ := by
    intro j z hz hc
    have hpos : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr (show G.Nonempty from ⟨z,hz⟩)
    rw [show u.t = s/(G.card:ℝ) from (eq_div_iff hpos.ne').mpr (by rw [mul_comm,u.mul_t])]
    exact le_of_not_gt (hsmall j z hz hc)
  have hrisk := fun j D hD => absolute_rate B hgh hm p.stable p.εnn hag j D (hok j D hD)
  have h₁ : (r:ℝ)*(G.card*((G.card+1:ℝ)*p.γ)) ≤ p.ν/2 := by
    have hle : (G.card:ℝ) ≤ N.card := by exact_mod_cast card_le_card hgn
    refine le_trans ?_ p.small
    exact mul_le_mul_of_nonneg_left (mul_le_mul hle
      (mul_le_mul_of_nonneg_right (add_le_add hle le_rfl) p.γpos.le)
      (mul_nonneg (by positivity) p.γpos.le) (by positivity)) (by positivity)
  obtain ⟨F,hF,hU,hR⟩ := choose_pool B W hgn p.a_lt p.s_le hbg u.tpos.le u.tlt
    u.mul_t p.βnn p.γpos.le (mul_nonneg (by norm_num) (mul_nonneg (by positivity) p.εnn))
    p.νpos p.Λpos hrows hsize hrare hrisk h₁ (by simpa only [Nat.cast_add,Nat.cast_one] using p.rare)
  obtain ⟨hfg,hfb⟩ := mem_powersetCard.mp hF
  exact ⟨F,hfg.trans hgh,hfb,W,hlabel,fun z hz => husers z (hfg hz),
    fun j z hz => hU j z (hfg hz),hR⟩

end
end BranchingPrune

end Lemmata.SpanningTreeXcLowerBound
