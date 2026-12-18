module

public import Lemmata.PerfectComm.Paper.Det.Test
public import Lemmata.PerfectComm.Deterministic.Time.Trace

@[expose] public section

/-! All final tests, as a deletion tree. Either list may certify the singleton remaining at a leaf. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det.Final
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)
open Lemmata.PerfectComm.Multi (slots slot_total)
variable {α : Type} {G F : SimpleGraph α} {l : Logbook α} {V U T B Z : Finset α}
  {m a t e r L J u d : ℕ} {f : Bool} {ρ : Report α}

def Clean (X U : Finset α) (_ : Unit) := ∀ x ∈ U, x ∈ X → ∀ y ∈ U, x = y
def Tested (l : Logbook α) (U : Finset α) (_ : Unit) :=
  ∀ f T, (f,T) ∈ l → Unique T U

variable [StabGen.Labels α]

def checks (G : SimpleGraph α) : Logbook α → Finset α → Unit → Tree α Unit
  | [],V,_ => .done V ()
  | (f,T)::s,V,_ => (test G f V T).bind (checks G s)

theorem append (G : SimpleGraph α) (s l : Logbook α) (V : Finset α) :
    checks G (s ++ l) V () = (checks G s V ()).bind (checks G l) := by
  induction s generalizing V with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨f,T⟩ := p
    rw [List.cons_append,checks,checks,Tree.bind_assoc]
    exact congrArg _ (funext fun U => funext (fun _ => ih U))

theorem succ {i : ℕ} (h : i < l.length) (G : SimpleGraph α) (V : Finset α) :
    checks G (l.take (i+1)) V () =
      (checks G (l.take i) V ()).bind fun U _ => test G l[i].1 U l[i].2 := by
  rw [List.take_succ_eq_append_getElem h,append]
  rfl

theorem checks_ok (pl : 0 < L)
    (ok : ∀ f T, (f,T) ∈ l → T.card < 2^L ∧ (color G f).IsIndepSet (T : Set α)) (V : Finset α) :
    Checked G V (l.length*(L+1)) (checks G l V ()) (Tested l) := by
  induction l generalizing V with
  | nil => exact .done (by simp [Tested])
  | cons p l ih =>
    obtain ⟨f,T⟩ := p
    rw [checks,List.length_cons,Nat.succ_mul,add_comm]
    have first := ok f T (List.mem_cons_self ..)
    apply (test_ok pl first.1 first.2 V).bind
    intro W _ _ hy
    apply (ih (fun g S m => ok _ _ (List.mem_cons_of_mem _ m)) W).mono le_rfl
    intro U sub _ all g S m
    rcases List.mem_cons.mp m with eq | old
    · cases eq; exact hy.sub sub
    · exact all g S old

theorem complete (h : Paper.Valid G Finish.white V m a t e r Z ρ)
    (pl : 0 < L) (cap : V.card < 2^L) (tl : L ≤ t) (el : L ≤ e) (U : Finset α) :
    Checked G U (2*m*(L+2)) (checks G ρ.2 U ()) (Clean (Z \ ρ.1)) := by
  obtain ⟨cov,st,_⟩ := finish h cap tl el
  have ok (f T) (mem : (f,T) ∈ ρ.2) :=
    And.intro ((card_le_card ((h.listed _ _ mem).trans (sdiff_subset.trans h.subset))).trans_lt cap)
      (st f T mem)
  apply (checks_ok pl ok U).mono
  · rw [slot_total,two_mul]
    exact Nat.mul_le_mul (Nat.add_le_add (h.active.len true) (h.active.len false)) (Nat.le_succ _)
  · intro W _ _ tests x xW hm
    rw [cov] at hm
    rcases mem_union.mp hm with a | b
    · obtain ⟨T,ht,xT⟩ := mem_biUnion.mp a
      exact tests true T (lane_mem.mp ht) x xW xT
    · obtain ⟨T,ht,xT⟩ := mem_biUnion.mp b
      exact tests false T (lane_mem.mp ht) x xW xT

end Lemmata.PerfectComm.Paper.Det.Final
