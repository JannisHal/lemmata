module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Dictionary

/-! Sufficiency with explicit polynomial size, a constant threshold, a
common honest encoding, and an exact nonnegative-rank correction. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
variable {X Y : Type} {p b Q N h : ℕ} {S : X → Y → ℝ} {fixed : Bool} {g : ℝ} {W : Cube p → Prop}

def volume (b t K : ℕ) := b+(length b+b*(tapes b t+tapes b t*K))

theorem probes : ∃ t K h : ℕ, ∀ {p b} (C : Cover p), C.Small b → (∃ v, C.accepts v) →
    ∃ P : Probe C.accepts h (tapes b t*(K+1)), Fintype.card P.V ≤ volume b t K := by
  obtain ⟨t,τ,hτ,ht⟩ := joint
  obtain ⟨K,hK⟩ := Compiler.compile (by decide : 0 < 7)
  obtain ⟨h,hh⟩ := exists_nat_gt (2*((K:ℝ)+1)/τ)
  refine ⟨t,K,h,?_⟩
  intro p b C hc hn
  obtain ⟨D,L,hs,hl⟩ := ht C hc hn
  choose T hT using fun j i => hK (L.T j i)
  have he := (div_lt_iff₀ hτ).mp hh
  refine ⟨hl.compile (C := T) hT (Nat.succ_pos _) hs he.le,(L.bound (K := K) hs).trans ?_⟩
  unfold volume; have := hc.1; gcongr

def scale (h : ℕ) : ℝ := 4*((h:ℝ)+2)
lemma scale_pos (h : ℕ) : 0 < scale h := by unfold scale; positivity

namespace Probe
variable (P : Probe W h N)
abbrev Rows (Q h N : ℕ) := Fin (4*Q) × Batch h N

def table (hq : 2*p+1 ≤ Q) (f : Form p) (e : Rows Q h N) :=
  P.block (f.entry hq e.1) (f.ask hq e.1) e.2

lemma row_count : Fintype.card (Rows Q h N) = 4*Q*((h+2)*N) := by
  simp [Rows,Batch,add_assoc]

lemma normalize (hq : 2*p+1 ≤ Q) (f : Form p) (x : Option P.V → Bool) :
    (Q:ℝ)*scale h * average (P.table hq f) x =
      (∑ i, P.score x (f.entry hq i) (f.ask hq i))/N := by
  have hQ : 0 < Q := by omega
  have hN := P.positive
  rw [average,row_count,Fintype.sum_prod_type]
  simp only [table,score,scale]; push_cast
  have ht : 0 < (h:ℝ)+2 := by positivity
  field_simp

lemma exact (hq : 2*p+1 ≤ Q) (v : Cube p) (hv : W v) : ∃ x, ∀ f : Form p,
    (Q:ℝ)*scale h * average (P.table hq f) x = f.gain Q v := by
  obtain ⟨x,hx⟩ := P.honest v hv
  refine ⟨x,fun f => ?_⟩
  rw [P.normalize]; simp only [hx,← mul_sum,f.slot_sum hq]
  exact mul_div_cancel_left₀ _ (by have := P.positive; positivity)

lemma lower (hq : 2*p+1 ≤ Q) (x : Option P.V → Bool) : ∃ v, W v ∧ ∀ f : Form p,
    (f.gain Q v:ℝ) ≤ (Q:ℝ)*scale h * average (P.table hq f) x := by
  obtain ⟨v,hv,he⟩ := P.sound x
  refine ⟨v,hv,fun f => ?_⟩
  rw [P.normalize,le_div_iff₀ (by have := P.positive; positivity),mul_comm,← f.slot_sum hq,mul_sum]
  exact sum_le_sum (fun _ _ => he _ _)
end Probe

/-- The extra rank is `(p+1)` times the original multiplier rank. The
multiplier itself is rescaled by a single absolute number. -/
theorem reweight {T P R : X → Y → ℝ} {a r : ℕ} (F : X → Form p) (s : Y → Cube p)
    (hp : RankLE P a) (hr : RankLE R r) (hi : ∀ x y, S x y = P x y*(F x).value (s y)+R x y)
    (hq : 2*p+1 ≤ Q) (he : ∀ x y, (Q:ℝ)*scale h * T x y = (F x).gain Q (s y)) :
    ∃ R', RankLE R' (r+(p+1)*a) ∧ ∀ x y,
      S x y = scale h * P x y * (T x y - 2/scale h) + R' x y := by
  let E := fun x y => (Q:ℝ)*(2+(F x).value (s y)) - (F x).gain Q (s y)
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hE : RankLE E (p+1) := Form.correction hq F s
  refine ⟨_,hr.add ((hE.mul hp).scale (by positivity : 0 ≤ (Q:ℝ)⁻¹)),?_⟩
  intro x y; rw [hi]; unfold E; rw [← he]
  have := scale_pos h; field_simp; ring

theorem residual {T : X → Y → ℝ} {scalar : Bool} (F : X → Form p) (s : Y → Cube p)
    (hr : Represents S (fun x y => (F x).value (s y)) scalar b) (hq : 2*p+1 ≤ Q)
    (he : ∀ x y, (Q:ℝ)*scale h * T x y = (F x).gain Q (s y)) :
    Represents S (fun x y => T x y - 2/scale h) scalar (b+(p+1)*b) := by
  obtain ⟨P,R,hp,hr,hc,hi⟩ := hr
  obtain ⟨R',hr',hi'⟩ := reweight F s hp hr hi hq he
  refine ⟨_,R',(hp.scale (scale_pos h).le).mono (by omega),hr',?_,hi'⟩
  intro ht; obtain ⟨a,ha,he⟩ := hc ht
  exact ⟨_,mul_pos (scale_pos h) ha,fun x y => congrArg (scale h * ·) (he x y)⟩

def budget (b t K h r : ℕ) := volume b t K + 1 + 4*(r*(b+1))*((h+2)*(tapes b t*(K+1))) + (b+(b+1)*b)

/-- A single choice of `t,K,h,r` works for every input size and both
reduction models. All variable and check counts and both ranks are bounded
by the displayed polynomial in the feature budget. -/
theorem sufficient (hg : 0 < g) : ∃ t K h r : ℕ, ∀ {X Y : Type} [Nonempty Y]
    {S : X → Y → ℝ} {fixed scalar b}, Features S fixed scalar b g →
    Unweighted S fixed scalar (budget b t K h r) (g/(2*scale h)) (2/scale h) := by
  obtain ⟨t,K,h,hP⟩ := probes
  obtain ⟨r,hr⟩ := exists_nat_gt (max (2:ℝ) (4/g))
  refine ⟨t,K,h,r,?_⟩
  rintro X Y _ S fixed scalar b ⟨p,C,F,s,hc,hm,hs,hg',hrank⟩
  have hp := hc.1
  let Q := r*(b+1)
  have hQ : 2*p+1 ≤ Q := by
    have hh : 2 ≤ r := by exact_mod_cast ((le_max_left _ _).trans hr.le : (2:ℝ) ≤ r)
    exact le_trans (by omega : 2*p+1 ≤ 2*(b+1)) (Nat.mul_le_mul_right _ hh)
  have he : 2*(p:ℝ)+1 ≤ Q*g/2 := by
    have hu := (div_lt_iff₀ hg).mp ((le_max_right _ _).trans_lt hr)
    unfold Q; push_cast
    linarith only [mul_le_mul_of_nonneg_right hu.le (by positivity : 0 ≤ (b:ℝ)+1),
      (Nat.cast_le.mpr hp : (p:ℝ) ≤ b)]
  obtain ⟨P,hv⟩ := hP C hc ⟨_,hs (Classical.arbitrary Y)⟩
  let N := tapes b t*(K+1)
  have hN : 0 < N := P.positive
  have hQ' : 0 < Q := by omega
  have hj : 0 < Fintype.card (Probe.Rows Q h N) := by rw [Probe.row_count]; positivity
  choose E hE using fun y => P.exact hQ _ (hs y)
  refine ⟨Option P.V,Probe.Rows Q h N,inferInstance,inferInstance,inferInstance,Fintype.card_pos_iff.mp hj,
    fun x => P.table hQ (F x),E,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_option]; unfold budget; omega
  · rw [Probe.row_count]; unfold budget N Q; omega
  · exact div_nonneg (by norm_num) (scale_pos _).le
  · rw [div_le_one (scale_pos _)]; unfold scale; linarith [Nat.cast_nonneg (α := ℝ) h]
  · intro ht x y i
    dsimp only [Probe.table]; rw [Form.same _ hQ (hm ht x y)]
    exact P.fixed _ _ _ _
  · intro x w
    obtain ⟨v,hw,hl⟩ := P.lower hQ w
    have h₁ := (F x).gap hQ v
    have h₂ := mul_le_mul_of_nonneg_left (hg' x v hw) (Nat.cast_nonneg (α := ℝ) Q)
    have hb : (Q:ℝ)*(2+g/2) ≤ (Q:ℝ)*scale h * average (P.table hQ (F x)) w := by
      linarith only [hl (F x),he,h₁,h₂]
    rw [mul_assoc (Q:ℝ) (scale h)] at hb
    have ht := le_of_mul_le_mul_left hb (by positivity : (0:ℝ) < Q)
    have hh := scale_pos h; field_simp; linarith
  · have hh := residual (T := fun x y => average (P.table hQ (F x)) (E y)) F s hrank hQ
      (h := h) (fun x y => hE y (F x))
    exact hh.weaken (by unfold budget; exact le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right b (Nat.add_le_add_right hp 1)) b) (Nat.le_add_left _ _))
end LPPCP.Frontier
