module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Mean

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Finite form of the lower bound on exact products for labeled branching columns.
All analytic hypotheses of the main theorem are scalar inequalities.
-/

namespace BranchingFinite
open Finset BranchingSpread BranchingLists BranchingLayer BranchingReuse
  BranchingDraw BranchingCore BranchingPrune BranchingTree BranchingMean
open BranchingReuse.Position
open scoped Classical
noncomputable section

def α (k : ℕ) : ℝ := 1/(20*(k:ℝ))
def β (k : ℕ) : ℝ := 1/(20*(k:ℝ)^2)

structure Budget (n h r s k : ℕ) where
  pool : Parameters n h r s (3*k-2) (2*s)
  q : ℕ
  w : ℝ
  τ : ℝ
  kpos : 1 ≤ k
  fits : 3*k+1 ≤ s
  qpos : 0 < q
  wpos : 0 < w
  wle : w ≤ 1
  wsmall : ((2*k+1:ℕ):ℝ)*w ≤ 1/2
  precise : 2 ≤ 1000*(k:ℝ)*w
  moment : (2:ℝ)^(2*k+1) * (1/4)^q ≤ τ
  crit : (2:ℝ)^(3*k+1)*pool.ν ≤ τ
  size : ((2*k+1:ℕ):ℝ) ≤ ((2*s:ℕ):ℝ) * theta q w
  cost : expense k r (2*s) ((pool.K+1)*pool.K) pool.Δ (theta q w)
    ((rate k w)^2) ((rate k w)^2 * rate ((k:ℝ)^2) w) pool.Λ < 1
  masspos : 0 < layerMass s k 1
  ratio : ((k:ℝ)^2 + 1/10) * (layerMass s k 2 - layerMass s k 1) ≤ layerMass s k 1 / 4
  err : (r:ℝ) * ((3*(k:ℝ)-1)*(3*(k:ℝ)*τ)) ≤ layerMass s k 1 / 4

variable {V : Type} [Fintype V] [DecidableEq V] {k r n m s : ℕ} {H F N : Finset V}
  {u : Fin r → Finset V → ℝ} {v : Fin r → Tree V k → ℝ}
  {o : V → Fin k} {w : Draw (Role k) F} {W : Bank V r} {U : Finset V → Bank V r}
  {τ : ℝ}

lemma Budget.τnn (p : Budget n m r s k) : 0 ≤ p.τ := (by positivity : (0:ℝ) ≤
    2^(2*k+1)*(1/4)^p.q).trans p.moment

lemma Budget.real_k (p : Budget n m r s k) : (1:ℝ) ≤ k := by exact_mod_cast p.kpos

def Ready (U : Finset V → Bank V r) (F : Finset V) (u : Fin r → Finset V → ℝ)
    (k : ℕ) (τ : ℝ) : Prop :=
  ∀ A j, ∀ I ⊆ F \ A, I.card = 2*k+1 →
    (∀ E ∈ U A j, E ⊆ I → E.card ≤ 2) →
    ∃ D ∈ U A j, D ⊆ I ∧ D.card ≤ 2 ∧
      ∀ z ∉ D, ∀ Y Z : Finset V, (∀ i ∈ I, i ≠ z → (i ∈ Y ↔ i ∈ Z)) →
      BranchingLists.cond (F \ A) I Y (normalized (u j) F A) ≤
      (1 + 1/(20*precision D k))*BranchingLists.cond (F \ A) I Z (normalized (u j) F A) + τ

lemma prepare_lists (p : Factorization H s u v) (b : Budget n m r s k) (hf : F.card = 2*s) :
    ∃ U : Finset V → Bank V r, Ready U F u k b.τ ∧
      ListBounds U k F.card (theta b.q b.w) ((rate k b.w)^2)
        ((rate k b.w)^2 * rate ((k:ℝ)^2) b.w) := by
  have he := fun (A : Finset V) (j : Fin r) =>
    numerical_list b.qpos b.real_k b.wpos b.wle b.wsmall b.precise b.moment
      (norm_nn (p.left j) F A) (norm_le (p.left j) F A) (F \ A)
  choose U hpair hall hquiet using he
  have hs : ((2*k+1:ℕ):ℝ) ≤ F.card * theta b.q b.w := by rw [hf]; exact b.size
  refine ⟨U,hquiet,theta_pos b.qpos b.wpos,sq_nonneg _,hs,?_,hpair,hall⟩
  refine le_trans ?_ hs
  exact_mod_cast (show 2 ≤ 2*k+1 by have := b.kpos; omega)

def profile (u : Fin r → Finset V → ℝ) (v : Fin r → Tree V k → ℝ)
    (w : Draw (Role k) F) (T : Tree V k) (j : Fin r) : Profile k where
  c := term u v w T j {center}
  x1 i := term u v w T j {x i}
  y1 i := term u v w T j {y i}
  xy i := term u v w T j {x i,y i}
  cy i := term u v w T j {center,y i}

lemma scaled (p : Factorization H s u v) (hf : F ⊆ H)
    (h : Function.Injective (value w)) (o : V → Fin k) (j : Fin r)
    {J K : Finset (Position k)} {a : ℝ} (ht : 0 ≤ τ)
    (hg : g u w j J ≤ (1+a) * g u w j K + τ) :
    term u v w (column w h o) j J ≤ (1+a)*term u v w (column w h o) j K + 3*(k:ℝ)*τ := by
  have hs := mul_le_mul_of_nonneg_left hg (amp_nn p w (column w h o) j)
  have he := mul_le_mul_of_nonneg_right (amp_le p hf h o j) ht
  unfold term
  linarith

theorem local_product (p : Factorization H s u v) (b : Budget n m r s k)
    (hf : F ⊆ H) (hb : F.card = 2*s) (ready : Ready U F u k b.τ)
    (sound : Sound N (supports H s u) W U w o)
    (hc : ∀ j, ∀ z ∈ F, critical (W j) z →
      ber F (1/2) (event (omitLabel (supports H s u j) z)) ≤ b.pool.ν)
    (j : Fin r) :
    ∃ D, Local (profile u v w (column w sound.inj o) j) D (α k) (β k) (3*(k:ℝ)*b.τ) := by
  let T := column w sound.inj o
  obtain ⟨E,hE,hs,h2,hquiet⟩ := ready (points w) j (inside w) (inside_sub sound.inj)
    (card_inside sound.inj) (sound.short j)
  obtain ⟨D,he,hd⟩ := lift_set sound.inj hs
  have hprec : 1/(20*precision E k) = acc D (α k) (β k) := by
    unfold precision acc α β
    rw [hd]
    split <;> rfl
  have step : ∀ z ∉ D, ∀ J K : Finset (Position k), (∀ t ≠ z, t ∈ J ↔ t ∈ K) →
      term u v w T j J ≤ (1+acc D (α k) (β k)) * term u v w T j K + 3*(k:ℝ)*b.τ := by
    intro z hz J K hflip
    have hn : coord w z ∉ E := by rw [← he,coord_mem sound.inj]; exact hz
    have hq := hquiet _ hn _ _ (flip sound.inj hflip)
    rw [hprec] at hq
    exact scaled p hf sound.inj o j b.τnn hq
  have outside : ∀ z ∉ D, term u v w T j {z} ≤ 3*(k:ℝ)*b.τ := by
    intro z hz
    have ht := step z hz {z} ∅ (fun t ht => by simp [ht])
    have hz0 : term u v w T j ∅ = 0 := full_zero p hf sound.inj o b.fits hb j
    simpa only [hz0,mul_zero,zero_add] using ht
  have hD := hd.le.trans h2
  refine ⟨D,hD,fun i => term_nn p w T j _,fun i => term_nn p w T j _,
    fun i => outside (x i),fun i => outside (y i),outside center,?_,?_,?_,?_,?_⟩
  · exact fun i hz => step _ hz _ _ (fun t ht => by simp [ht])
  · exact fun i hz => step _ hz _ _ (fun t ht => by simp [ht])
  · exact fun i hz => step _ hz _ _ (fun t ht => by simp [ht])
  · exact fun i hz => step _ hz _ _ (fun t ht => by simp [ht])
  · intro i hx hy
    have hpair := xy_special (U := U) (j := j) sound.inj hD (by rwa [he]) hx hy
    exact boundary p hf sound hc b.τnn b.crit i j hpair

theorem neg_mass (p : Factorization H s u v) (hf : F ⊆ H) (h : Function.Injective (value w))
    (o : V → Fin k) (hs : 3*k+1 ≤ s) (hb : F.card = 2*s) :
    (∑ j, negTotal (profile u v w (column w h o) j)) =
      ((k:ℝ)^2+1) * layerMass s k 1 := by
  have hm := mass p hf h o hs hb
  unfold negTotal profile
  dsimp only
  rw [sum_add_distrib,← mul_sum,sum_comm]
  simp only [sum_add_distrib,hm,cost_x,cost_y,cost_c,card_singleton,
    one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem pos_mass (p : Factorization H s u v) (hf : F ⊆ H) (h : Function.Injective (value w))
    (o : V → Fin k) (hs : 3*k+1 ≤ s) (hb : F.card = 2*s) :
    (∑ j, ∑ i, (profile u v w (column w h o) j).xy i) = (k:ℝ) * layerMass s k 2 ∧
    (∑ j, ∑ i, (profile u v w (column w h o) j).cy i) =
      (k:ℝ) * ((k:ℝ)-1) * layerMass s k 2 := by
  have hm := mass p hf h o hs hb
  constructor <;> rw [sum_comm] <;> simp [profile,hm,mul_assoc]

lemma tolerances (hk : 1 ≤ k) : β k ≤ α k ∧ 0 ≤ β k ∧
    (k:ℝ) * α k ≤ 1/20 ∧ (k:ℝ)^2 * β k ≤ 1/20 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  unfold α β
  refine ⟨one_div_le_one_div_of_le (by positivity) ?_,by positivity,?_,?_⟩
  · nlinarith
  · field_simp
    exact le_rfl
  · field_simp
    exact le_rfl

theorem impossible (p : Factorization H s u v) (b : Budget n m r s k)
    (hf : F ⊆ H) (hb : F.card = 2*s) (ready : Ready U F u k b.τ)
    (sound : Sound N (supports H s u) W U w o)
    (hc : ∀ j, ∀ z ∈ F, critical (W j) z →
      ber F (1/2) (event (omitLabel (supports H s u j) z)) ≤ b.pool.ν) : False := by
  choose deps hh using local_product p b hf hb ready sound hc
  obtain ⟨ha,hβ,hka,hkb⟩ := tolerances b.kpos
  obtain ⟨hx,hy⟩ := pos_mass p hf sound.inj o b.fits hb
  exact deficit b.kpos _ deps _ _ ha hβ hka hkb hh (neg_mass p hf sound.inj o b.fits hb)
    hx hy b.masspos (bin_nonneg _ (by norm_num) (by norm_num) _) b.ratio b.err

/-- Arbitrary products on the entire s-layer of H and every labeled
branching column on V. There is no symmetry assumption. -/
def Represents (H : Finset V) (s k r : ℕ) : Prop :=
  ∃ u : Fin r → Finset V → ℝ, ∃ v : Fin r → Tree V k → ℝ,
    (∀ j, ∀ S ∈ H.powersetCard s, 0 ≤ u j S) ∧
    (∀ j T, 0 ≤ v j T) ∧
    ∀ S ∈ H.powersetCard s, ∀ T, entry T S = ∑ j, u j S * v j T

omit [DecidableEq V] in
lemma padded (h : Represents H s k r) :
    ∃ u : Fin r → Finset V → ℝ, ∃ v : Fin r → Tree V k → ℝ, Factorization H s u v := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  let f := fun j S => if S ∈ H.powersetCard s then u j S else 0
  refine ⟨f,v,?_,hv,?_,?_⟩
  · intro j S
    unfold f
    split
    · exact hu _ _ (by assumption)
    · exact le_rfl
  · intro j S hs
    simp [f,mem_powersetCard,hs]
  · intro T S hs
    by_cases hc : S.card = s
    · have hm := mem_powersetCard.mpr ⟨hs,hc⟩
      rw [ite_eq_left hc,he _ hm]
      apply sum_congr rfl
      intro j _
      rw [show f j S = u j S from ite_eq_left hm,mul_comm]
    · simp [f,mem_powersetCard,hc]

/-- Finite obstruction. The budget contains numbers and inequalities alone.
In particular it is independent of the real factors and their supports. -/
theorem lower (H : Finset V) (b : Budget (Fintype.card V) H.card r s k) :
    ¬ Represents H s k r := by
  intro h
  obtain ⟨u,v,p⟩ := padded h
  rw [← card_univ] at b
  let bp := b.pool
  obtain ⟨F,hf,hb,W,hw,hu,hc,hr⟩ :=
    prepare (subset_univ H) (supports H s u) (support_size H s u) bp
  have hb' : 0 < F.card := by have := b.fits; omega
  let _ : Nonempty ↥F := (card_pos.mp hb').to_subtype
  obtain ⟨U,hready,hlist⟩ := prepare_lists p b hb
  have he : expense k r F.card ((bp.K+1)*bp.K) bp.Δ (theta b.q b.w)
      ((rate k b.w)^2) ((rate k b.w)^2 * rate ((k:ℝ)^2) b.w) bp.Λ < 1 := by
    rw [hb]
    exact b.cost
  obtain ⟨w,o,hs⟩ := select b.kpos hlist (by have := b.fits; omega) hw hu hr he
  exact impossible p b hf hb hready hs hc

end
end BranchingFinite

end Lemmata.SpanningTreeXcLowerBound
