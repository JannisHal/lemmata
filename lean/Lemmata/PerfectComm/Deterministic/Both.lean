module

public import Lemmata.PerfectComm.Deterministic.Orientation
public import Lemmata.PerfectComm.Multi.Increase

@[expose] public section

/-! Composition in the two orientations. The second sample is drawn
with the first orientation's actual discount in the test. Thus no
independence between colors, samples or messages is assumed. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots demand slot_len slot_append append_log)
open Lemmata.PerfectComm (Perfect)
open Tests

variable {α : Type} {G : SimpleGraph α} {l r s : Logbook α} {f : Bool}
  {U W V : Finset α} {a : Plan} {μ t : α → ℝ} {d : α → ℕ} {q p : ℝ}

theorem lane_zero {g : Bool} (one : ∀ b S, (b,S) ∈ l → b = f) (ne : g ≠ f) :
    slots g l = 0 ∧ ∀ x, hits g x l = 0 := by
  induction l with
  | nil => simp [slots,hits]
  | cons i l ih =>
    obtain ⟨b,S⟩ := i
    have eq := one b S (by simp)
    obtain ⟨h,e⟩ := ih (fun c T ht => one c T (List.mem_cons.mpr (.inr ht)))
    simp [slots,hits,eq,ne,h,e]

theorem hits_append (f : Bool) (x : α) (l r : Logbook α) :
    hits f x (l ++ r) = hits f x l + hits f x r := by
  induction l with
  | nil => simp [hits]
  | cons i l ih =>
    obtain ⟨b,S⟩ := i
    rw [List.cons_append,hits,hits,ih,add_assoc]

def amount (μ : α → ℝ) (q : ℝ) (V : Finset α) (d : α → ℕ) :=
  Weighted.mass (fun x => μ x * q ^ d x) V

theorem bill_split (μ : α → ℝ) (q : ℝ) (V : Finset α) (d e : α → ℕ) :
    bill μ (fun x => q^e x) q V d = amount μ q V (fun x => d x + e x) := by
  unfold bill amount
  simp only [pow_add,mul_comm (q ^ e _)]

theorem pow_unit (pq : 0 < q) (sq : q ≤ 1) (d : α → ℕ) :
    UnitWeight (fun x => q^d x) :=
  fun _ => ⟨pow_nonneg pq.le _,pow_le_one₀ pq.le sq⟩

namespace Plan

def price (a : Plan) := a.cfg.m*a.cfg.bits + a.cfg.m*a.cfg.bits

def need (l : Logbook α) (x : α) := demand true l x + demand false l x

structure Combined (a : Plan) (G : SimpleGraph α) (V : Finset α) (μ : α → ℝ)
    (l : Logbook α) (U : Finset α) (s : Logbook α) : Prop where
  length : ∀ f, slots f s ≤ a.cfg.m
  inside : ∀ b S, (b,S) ∈ s → S ⊆ V
  log : Logged G μ a.cfg.tol s
  charge : amount μ a.q U (freq s) ≤ 2*amount μ a.q V (need l) + 3*a.error

theorem error_nn {n : ℕ} (ok : a.Valid n) : 0 ≤ a.error := by
  have := ok.sparse
  have := ok.step
  unfold error Slot.allowance Slot.tol
  positivity

theorem combine (pr : NN μ) {n : ℕ} (ok : a.Valid n)
    (wv : W ⊆ V)
    (first : a.Result G true V μ (fun x => a.q ^ demand false l x) (demand true l) W r)
    (second : a.Result G false W μ (fun x => a.q ^ hits true x r) (demand false l) U s) :
    Combined a G V μ l U (r ++ s) := by
  obtain ⟨r0,rh⟩ := lane_zero (l:=r) (g:=false) (f:=true)
    (fun b T ht => (first.lane b T ht).1) (by decide)
  obtain ⟨s0,sh⟩ := lane_zero (l:=s) (g:=true) (f:=false)
    (fun b T ht => (second.lane b T ht).1) (by decide)
  refine ⟨?_,?_,append_log first.log second.log,?_⟩
  · intro f
    rw [slot_append]
    cases f
    · rw [r0,zero_add]; exact (slot_len ..).trans_eq second.length
    · rw [s0,add_zero]; exact (slot_len ..).trans_eq first.length
  · intro b T ht
    rcases List.mem_append.mp ht with hr | hs
    · exact (first.lane b T hr).2
    · exact (second.lane b T hs).2.trans wv
  · have eq : freq (r ++ s) = fun x => hits false x s + hits true x r := by
      funext x
      simp [freq,hits_append,rh,sh,add_comm]
    have hc := first.cost
    have hd := second.cost
    rw [bill_split,bill_split] at hc hd
    have er := error_nn ok
    have pn := ok.pos
    have ml : 0 ≤ amount μ a.q V (fun x => demand true l x + demand false l x) :=
      sum_nonneg fun x _ => mul_nonneg (pr x) (pow_nonneg pn.le _)
    rw [eq]
    unfold need
    simp only [add_comm (demand false l _) (hits true _ r)] at hd
    linarith only [hc,hd,er,ml]

variable [Fintype α] [Labels α] [Nonempty α]

def both (a : Plan) (G : SimpleGraph α) (V : Finset α) (μ : α → ℝ) (l : Logbook α) :=
  (a.run G true V l μ (fun x => a.q ^ demand false l x)).bind fun W r =>
    (a.run G false W l μ (fun x => a.q ^ hits true x r)).bind fun U s =>
      .done U (r ++ s)

theorem both_ok (v : a.Valid (Fintype.card α)) (pg : Perfect G) (pr : Prob μ)
    (log : Logged G μ a.p l) (len : ∀ g, slots g l ≤ 2*a.cfg.m)
    (V : Finset α) :
    Checked G V a.price (a.both G V μ l) (a.Combined G V μ l) := by
  apply (a.run_ok v pg pr log len (pow_unit v.pos v.disc (demand false l)) true V).bind
  intro W wv r first
  apply (a.run_ok v pg pr log len (pow_unit v.pos v.disc (fun x => hits true x r)) false W).thenDo
    (n:=0) le_rfl
  intro U _ s second
  exact .done (combine pr.1 v wv first second)

end Plan
end Lemmata.PerfectComm.StabGen
