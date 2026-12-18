module

public import Lemmata.PerfectComm.Deterministic.Sharp.Seed

@[expose] public section

/-! Initial lists with at most thirty entries per bit of progress.
The number of pure cuts is bounded by the slower decrease in mass. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}
open Lemmata.PerfectComm.Multi (slot_len)

namespace Seed
variable {l r : Logbook α} {f : Bool} {e t : ℕ} {R : ℝ}
variable [Labels α]

theorem walk_ok (pg : Perfect G) (nn : NN w) (big : 23 ≤ e+m)
    (sub : U ⊆ V) (len : l.length ≤ m)
    (logged : Logged G w (Weighted.mass w V / 2^e) l)
    (progress : Guard (Weighted.mass w V / 2^t) (Weighted.mass (damp w 1 l) U) n (m-l.length)) :
    Checked G U (n+(m-l.length)*(23*(e+m))) (walk G m e w n U l)
      (Stage G w V m 1 t e) := by
  induction n generalizing U l with
  | zero =>
    rw [walk]
    exact .done ⟨fun f => (slot_len l f).trans len,logged,by simpa using progress.1⟩
  | succ n ih =>
    let u := damp w 1 l
    have nu := damp_nn nn 1 l
    by_cases active : l.length < m ∧ 0 < Weighted.mass u U
    · have choice := select_ok (no5_of_perfect pg) (norm_nn nu U)
        (norm_full active.2) (norm_bound nu active.2)
      change Checked G U _ ((tick G m e w U l).bind (walk G m e w n)) _
      unfold tick
      dsimp only
      rw [ite_eq_left active]
      change valid G (normalize (damp w 1 l) U) _ at choice
      generalize hc : select G (normalize (damp w 1 l) U) U = c at choice ⊢
      let F := color G c.2.1
      let X := c.2.2.1
      let q := Weighted.mass u U / 2^(e+m)
      have p := active.2
      have pq : 0 < q := div_pos p (by positivity)
      change valid G _ c at choice
      unfold valid at choice
      unfold act
      dsimp only
      by_cases hole : c.1 = true
      · rw [ite_eq_left hole] at choice
        rw [ite_eq_left hole,Tree.bind_assoc]
        apply (pair_msg choice p).thenDo (n:=n+(m-l.length)*(23*(e+m))) (by omega)
        intro Y yu _ gain
        exact ih (yu.trans sub) len logged (progress.hole p.le gain)
      · rw [ite_eq_right hole] at choice
        rw [ite_eq_right hole,Tree.bind_assoc]
        have cap : Weighted.mass u (X ∩ U) ≤ 2^(e+m)*q :=
          (nu.mono inter_subset_right).trans_eq (by unfold q u; field_simp)
        have rem : m - l.length = (m-(l.length+1))+1 := by have := active.1; omega
        have cost : 23*(e+m) + (n+(m-(l.length+1))*(23*(e+m))) ≤
            n+1+(m-l.length)*(23*(e+m)) := by
          rw [rem,Nat.succ_mul (m-(l.length+1))]
          omega
        apply (High.query_ok ((clean_of_perfect pg).color c.2.1) nu pq (by omega) cap U).thenDo cost
        intro Y yu Z hit
        let C := High.cold F u (X ∩ U) q
        have half : q ≤ Weighted.mass u U / total := by
          apply div_le_div_of_nonneg_left p.le (by norm_num [total])
          exact (by norm_num [total] : total = (2:ℝ)^23).le.trans
            (pow_le_pow_right₀ (by norm_num) big)
        have gain : Weighted.mass (damp w 1 ((c.2.1,C)::l)) Y ≤ Weighted.mass u U * fast := by
          rw [show (c.2.1,C)::l = [(c.2.1,C)] ++ l from rfl,damp_append]
          exact sparsify_gain nu p choice pq half hit.1 yu hit.2 c.2.1
        have entry : Logged G u (Weighted.mass u U / 2^(e+m)) [(c.2.1,C)] :=
          Logged.cons (by simp [Logged]) (High.cold_sparse nu F _ _)
        have capU : Weighted.mass u U ≤ Weighted.mass w V := (damp_total nn _ _ _).trans (nn.mono sub)
        have log := step_original (t:=e) nn capU (by omega) entry
        rw [rem] at progress
        rw [Tree.bind]
        exact ih (l:=(c.2.1,C)::l) (yu.trans sub) (by simpa using active.1) (logged.cons (log c.2.1 C (by simp)))
          (progress.spot p.le gain)
    · rw [stop active]
      refine .done ⟨fun f => (slot_len l f).trans len,logged,?_⟩
      by_cases small : l.length < m
      · exact (le_of_not_gt (fun gt => active ⟨small,gt⟩)).trans
          (div_nonneg (nn.pos V) (by positivity))
      · have eq : m-l.length = 0 := by omega
        simpa [eq] using progress.2

theorem implements (pg : Perfect G) (eq : m = 30*t) (big : 23 ≤ e+m) :
    Implements G m 1 t e (cost m e t) (build G m e t) := by
  intro V w nn
  apply walk_ok (l:=[]) (U:=V) (n:=rounds t) (t:=t) pg nn big le_rfl (Nat.zero_le _) (by simp [Logged])
  simpa only [eq,List.length_nil,Nat.sub_zero,damp_nil] using Guard.begin (nn.pos V) t

end Seed
end Lemmata.PerfectComm.StabGen.Sharp
