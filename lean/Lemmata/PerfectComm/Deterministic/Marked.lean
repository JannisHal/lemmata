module

public import Lemmata.PerfectComm.Deterministic.Tests
public import Lemmata.PerfectComm.Deterministic.Coloring

@[expose] public section

/-! The forbidden pairs are computed directly from the old lists. The
request is halved in each orientation separately, which also handles
vertices present in both orientations. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm
open Weighted Iterated Colored
open Lemmata.PerfectComm.Multi (slots demand slot_total)
open Tests

structure Plan where
  cfg : Slot
  M : ℕ
  ρ : ℝ
  p : ℝ
  q : ℝ

namespace Plan

def error (a : Plan) : ℝ := 9*a.ρ + a.cfg.m*a.cfg.allowance a.p

structure Valid (a : Plan) (n : ℕ) : Prop where
  slot : a.cfg.Valid
  many : 0 < a.M
  step : 0 < a.ρ
  low : a.ρ ≤ 1/2
  sparse : 0 ≤ a.p
  allowed : a.M * (4*a.cfg.m*a.p) ≤ a.ρ
  log : Real.log ((2:ℝ)*(n+1)^((4*a.cfg.m+12)*a.cfg.m)) < a.M*a.ρ^2
  pos : 0 < a.q
  disc : a.q ≤ 1
  rate : ∃ r : ℝ, 0 ≤ r ∧ a.cfg.m*r ≤ 1/17 ∧ 12*a.cfg.θ ≤ a.q*r

end Plan

namespace Marked

variable {α : Type} {G : SimpleGraph α} {l : Logbook α} {f : Bool}
  {S : Finset α} {b : ℕ} {a : Plan} {μ : α → ℝ}

theorem hits_slots (f : Bool) (x : α) (l : Logbook α) : hits f x l ≤ slots f l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    rw [hits,slots]
    by_cases h : f = g
    · subst g
      simp only [↓reduceIte,true_and]
      split <;> omega
    · simpa [hits,slots,h]

theorem size (len : slots f l ≤ 2*b) (x : α) : demand f l x ≤ b := by
  have := (hits_slots f x l).trans len
  unfold demand
  omega

def requests (l : Logbook α) (f : Bool) (S : Finset α) (x : α) :=
  if x ∈ S then demand f l x else 0

theorem load (len : slots f l ≤ 2*b) (clear : Clear G l S) :
    Load (color G f) (requests l f S) b := by
  intro K cl
  have kc : (color G f).IsClique ((K ∩ S : Finset α) : Set α) :=
    fun _ hx _ hy ne => cl (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
  have le := (Multi.tally clear inter_subset_right kc).trans len
  unfold requests demand
  rw [sum_ite_mem]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_sum]
  exact (sum_le_sum (fun x _ => Nat.mul_div_le (hits f x l) 2)).trans le

variable [Fintype α]

def avoid (G : SimpleGraph α) (l : Logbook α) (x : α) :=
  univ.filter fun y => ∃ t ∈ l, x ∈ t.2 ∧ y ∈ t.2 ∧ (color G t.1).Adj x y

theorem settings_of_bound (pr : Prob μ) (step : 0 < a.ρ) (low : a.ρ ≤ 1/2)
    (hp : 0 ≤ a.p) (allowed : a.M * (4*a.cfg.m*a.p) ≤ a.ρ)
    (log : Logged G μ a.p l) (len : ∀ f, slots f l ≤ 2*a.cfg.m) :
    Sample.Settings μ (avoid G l) a.ρ (4*a.cfg.m*a.p) a.M := by
  refine ⟨pr,step,low,by positivity,?_,allowed,?_,?_⟩
  · intro x
    obtain ⟨E,em,hit⟩ := block_one pr.1 hp log x
    have sub : avoid G l x ⊆ E := by
      intro y hy
      obtain ⟨⟨g,T⟩,ht,xt,yt,xy⟩ := (mem_filter.mp hy).2
      exact hit g T ht xt y yt xy
    have small : l.length ≤ 4*a.cfg.m := by rw [slot_total]; have := len true; have := len false; omega
    exact (pr.1.mono sub).trans (em.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast small) hp))
  · intro x y h
    obtain ⟨t,ht,yt,xt,yx⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,t,ht,xt,yt,yx.symm⟩
  · intro x h
    obtain ⟨_,_,_,_,xx⟩ := (mem_filter.mp h).2
    exact xx.ne rfl

theorem settings (v : a.Valid (Fintype.card α)) (pr : Prob μ)
    (log : Logged G μ a.p l) (len : ∀ f, slots f l ≤ 2*a.cfg.m) :
    Sample.Settings μ (avoid G l) a.ρ (4*a.cfg.m*a.p) a.M :=
  settings_of_bound (a:=a) pr v.step v.low v.sparse v.allowed log len

theorem clear (ok : ∀ x ∈ S, ∀ y ∈ S, y ∉ avoid G l x) : Clear G l S := by
  intro g T ht x xs xt y ys yt adj
  exact ok x xs y ys (mem_filter.mpr ⟨mem_univ _,(g,T),ht,xt,yt,adj⟩)

theorem log_bound (v : a.Valid (Fintype.card α)) :
    Real.log (Fintype.card (Bool × Code α a.cfg.m)) < a.M*a.ρ^2 := by
  have nm : Nonempty (Names α a.cfg.m) :=
    ⟨⟨∅,mem_choices.mpr ⟨empty_subset _,by simp⟩⟩⟩
  have pos : 0 < (Fintype.card (Bool × Code α a.cfg.m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply lt_of_le_of_lt (Real.log_le_log pos _) v.log
  exact_mod_cast Tests.count α a.cfg.m

end Marked
end Lemmata.PerfectComm.StabGen
