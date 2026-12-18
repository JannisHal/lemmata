module

public import Lemmata.PerfectComm.Deterministic.Stage
public import Lemmata.PerfectComm.Deterministic.Rodl

@[expose] public section

/-! Initial lists. At each step record the low-degree part of one
fixed-density sparse set, and remove all high vertices except those
covered by a public menu entry. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Base
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots slot_len append_log pack_mass)
open Lemmata.PerfectComm (Perfect)

variable {α : Type} {G : SimpleGraph α} {l r : Logbook α} {f : Bool}
  {U X V T S : Finset α} {w : α → ℝ} {a e i m k b d J H : ℕ} {p q : ℝ}

def loss (d : ℕ) := Weak.fraction d / 4

def Deep (d : ℕ) := ((d:ℝ)+2)*256 ≤ 2^d

def Wide (d H : ℕ) := 16 ≤ H ∧ 256 ≤ H * Weak.fraction d

theorem wide_exists (d : ℕ) : ∃ H, Wide d H := by
  obtain ⟨H,h⟩ := exists_nat_ge (256 / Weak.fraction d)
  refine ⟨H+16,by omega,?_⟩
  apply (div_le_iff₀ (Weak.positive d)).mp
  exact h.trans (by exact_mod_cast Nat.le_add_right H 16)

theorem loss_le (d : ℕ) : loss d ≤ 1 := by unfold loss; linarith [Weak.le_one d]
theorem loss_pos (d : ℕ) : 0 < loss d := div_pos (Weak.positive d) (by norm_num)

theorem progress (nn : NN w) (tv : T ⊆ V) (big : Weak.fraction d * Weighted.mass w V ≤ Weighted.mass w T)
    (pq : 0 < q) (small : q ≤ Weighted.mass w T / 256)
    (sp : Sparse (color G f) w T (Weighted.mass w T / 256))
    (pack : Pack (Piece (color G f) w T q) 12 S)
    (uv : U ⊆ V) (hit : ∀ x ∈ U, x ∈ hot (color G f) w T q → x ∈ S) :
    Weighted.mass (damp w 4 [(f,High.cold (color G f) w T q)]) U ≤ Weighted.mass w V * (1-loss d) := by
  let F := color G f
  let C := High.cold F w T q
  let B := S ∩ hot F w T q
  let D := damp w 4 [(f,C)]
  have split : U ⊆ (V \ T) ∪ (C ∪ B) := by
    intro x hx
    by_cases xt : x ∈ T
    · by_cases hot : x ∈ hot F w T q
      · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_inter.mpr ⟨hit x hx hot,hot⟩))))
      · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_sdiff.mpr ⟨xt,hot⟩))))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨uv hx,xt⟩))
  have cheap : Weighted.mass D C ≤ Weighted.mass w T / 16 := by
    apply le_trans _ (div_le_div_of_nonneg_right (nn.mono (show C ⊆ T from sdiff_subset))
      (by norm_num : (0:ℝ) ≤ 16))
    unfold Weighted.mass
    rw [sum_div]
    refine sum_le_sum fun x hx => ?_
    have eq : freq [(f,C)] x = 1 := by cases f <;> simp [freq,hits,hx]
    simp [D,damp,eq]
    norm_num
  have high : Weighted.mass D B ≤ 24 * (Weighted.mass w T / 256) :=
    (damp_total nn _ _ _).trans (pack_mass nn pq small sp pack)
  have dn : NN D := damp_nn nn _ _
  have rem : Weighted.mass w (V \ T) + Weighted.mass w T = Weighted.mass w V := sum_sdiff tv
  apply (dn.cover split).trans
  apply (add_le_add (damp_total nn _ _ _) ((dn.join ..).trans (add_le_add cheap high))).trans
  unfold loss
  linarith only [big,rem,nn.pos T]

structure Step (d e : ℕ) (G : SimpleGraph α) (w : α → ℝ) (V U : Finset α)
    (l : Logbook α) : Prop where
  len : l.length ≤ 1
  log : Logged G w (Weighted.mass w V / 2^e) l
  total : Weighted.mass (damp w 4 l) U ≤ Weighted.mass w V * (1-loss d)

def side (G : SimpleGraph α) (w : α → ℝ) (T : Finset α) :=
  if Sparse G w T (Weighted.mass w T / 256) then true else false

theorem side_ok (ok : Weak.OK G w V d T) :
    Sparse (color G (side G w T)) w T (Weighted.mass w T / 256) := by
  unfold side
  split
  next h => exact h
  next h => exact ok.2.2.resolve_left h

variable [Fintype α] [Labels α]

def step (G : SimpleGraph α) (d e : ℕ) : Routine α := fun V w =>
  if 0 < Weighted.mass w V then
    let T := Weak.pick G w V d
    let f := side G w T
    let F := color G f
    let q := Weighted.mass w V / 2^e
    (High.query F f V w T q e).bind fun U _ => .done U [(f,High.cold F w T q)]
  else .done V []

theorem step_ok (pg : Perfect G) (depth : Deep d) (pe : 0 < e)
    (enough : 256 ≤ (2:ℝ)^e * Weak.fraction d) (V : Finset α) (nn : NN w) :
    Checked G V (23*e) (step G d e V w) (Step d e G w V) := by
  unfold step
  split
  next pos =>
    let T := Weak.pick G w V d
    let f := side G w T
    let q := Weighted.mass w V / 2^e
    have pq : 0 < q := by unfold q; positivity
    have clean := clean_of_perfect pg
    have ok := Weak.pick_ok clean.red.five nn pos depth
    have cap : Weighted.mass w T ≤ 2^e * q := (nn.mono ok.1).trans_eq (by unfold q; field_simp)
    have small : q ≤ Weighted.mass w T / 256 := by
      unfold q
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have big := mul_le_mul_of_nonneg_right enough pos.le
      have massT : Weak.fraction d * Weighted.mass w V ≤ Weighted.mass w T := ok.2.1
      linarith only [big,mul_le_mul_of_nonneg_left massT (by positivity : 0 ≤ (2:ℝ)^e)]
    apply (High.query_ok (clean.color f) nn pq pe cap V).thenDo (n:=0) le_rfl
    intro U uv S hit
    exact .done ⟨le_rfl,Logged.cons (by simp [Logged]) (High.cold_sparse nn _ _ _),
      progress nn ok.1 ok.2.1 pq small (side_ok ok) hit.1 uv hit.2⟩
  next notPos =>
    have zero := le_antisymm (le_of_not_gt notPos) (nn.pos V)
    exact .done ⟨by simp,by simp [Logged],by simp [zero]⟩

def run (G : SimpleGraph α) (d m : ℕ) : ℕ → Routine α
  | 0 => fun V _ => .done V []
  | i+1 => fun V w =>
    (run G d m i V w).bind fun U l =>
      (step G d (260*m) U (damp w 4 l)).bind fun W r => .done W (r ++ l)

theorem run_ok (pg : Perfect G) (depth : Deep d) (pm : 0 < m)
    (enough : 256 ≤ (m:ℝ) * Weak.fraction d) (V : Finset α) (nn : NN w) (hi : i ≤ m) :
    Checked G V (i*(23*(260*m))) (run G d m i V w) fun U l =>
      l.length ≤ i ∧ Logged G w (Weighted.mass w V / 2^(256*m)) l ∧
        Weighted.mass (damp w 4 l) U ≤ Weighted.mass w V * (1-loss d)^i := by
  induction i with
  | zero =>
    rw [run]
    exact .done ⟨le_rfl,by simp [Logged],by simp⟩
  | succ i ih =>
    rw [run,Nat.succ_mul]
    apply (ih (by omega)).bind
    intro U sub l left
    have em : (m:ℝ) ≤ 2^(260*m) := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show m ≤ 260*m by omega))
    have cap := enough.trans (mul_le_mul_of_nonneg_right em (Weak.positive d).le)
    apply (step_ok pg depth (by omega) cap U (damp_nn nn 4 l)).thenDo (n:=0) le_rfl
    intro W _ r right
    have size : 256*m+4*l.length ≤ 260*m := by have := left.1; omega
    have le := (damp_total nn 4 l U).trans (nn.mono sub)
    apply Checked.done
    refine ⟨by rw [List.length_append]; have := left.1; have := right.len; omega,
      append_log (step_original nn le size right.log) left.2.1,?_⟩
    rw [damp_append,pow_succ,← mul_assoc]
    exact right.total.trans (mul_le_mul_of_nonneg_right left.2.2 (sub_nonneg.mpr (loss_le d)))

theorem initial (pg : Perfect G) (depth : Deep d) (wide : Wide d H)
    (pj : 0 < J) (mul : m = H*J) :
    Implements G m 4 (24*J) (256*m) (5980*m^2) (run G d m m) := by
  have hm : H ≤ m := mul.symm ▸ Nat.le_mul_of_pos_right H pj
  have pos := wide.1
  have big := wide.2
  have em : 256 ≤ (m:ℝ) * Weak.fraction d :=
    big.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Weak.positive d).le)
  intro V w nn
  apply (run_ok pg depth (by omega) em V nn le_rfl).mono (by exact le_of_eq (by ring))
  rintro U _ l ⟨len,log,low⟩
  refine ⟨fun f => (slot_len l f).trans len,log,?_⟩
  have time : ((24*J:ℕ):ℝ) ≤ m * loss d := by
    rw [mul]
    push_cast
    unfold loss
    linarith only [mul_le_mul_of_nonneg_right big (Nat.cast_nonneg J),Nat.cast_nonneg (α:=ℝ) J]
  exact low.trans ((mul_le_mul_of_nonneg_left (shrink_pow (loss_le d) time)
    (nn.pos V)).trans_eq (by ring))

end Lemmata.PerfectComm.StabGen.Base
