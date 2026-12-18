module

public import Lemmata.BoundedIndependence.FixedHost.Metric
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
Preserve the positions of phase changes. Instead of producing one bit per
variable, produce a bit per occurrence. Each row is satisfied exactly.
The variation of these bits along all routes is paid by missing incidences.
No degree bound, random host or ownership condition is used here.
-/
namespace FixedHost
open Finset
variable {V J : Type}

def mismatch (x y : Bool) : ℕ := if x = y then 0 else 1

lemma mismatch_tri (x y z : Bool) :
    mismatch x z ≤ mismatch x y + mismatch y z := by
  cases x <;> cases y <;> cases z <;> decide

def tv : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => mismatch a b + tv (b :: xs)

namespace Switch

def initial (s : Switch) : Bool := decide (s.p = 0)
def finalBit (s : Switch) : Bool := decide (s.q = 0)
def energy (s : Switch) (x : Bool) : ℕ :=
  mismatch s.initial x + mismatch x s.finalBit

lemma base_energy (s : Switch) : s.energy s.initial = s.change := by
  have := s.p_le
  have := s.q_le
  simp only [energy,initial,finalBit,mismatch,change,ite_true,zero_add,decide_eq_decide]
  split_ifs <;> omega

lemma free (s : Switch) (h : s.change ≠ 0) (x : Bool) : s.energy x = s.change := by
  have he := s.base_energy
  have hn : s.initial ≠ s.finalBit := by
    intro heq
    simp [energy,heq,mismatch] at he
    exact h he.symm
  simp only [energy] at *
  revert he hn
  generalize s.initial = a
  generalize s.finalBit = b
  cases a <;> cases b <;> cases x <;> simp [mismatch]

lemma energy_le (s : Switch) (x : Bool) : s.energy x ≤ 2 := by
  unfold energy mismatch
  split_ifs <;> omega

end Switch

/-- Each row has a degree-two guard on either side. A missing edge
    to one of them must be charged on its guard end. -/
def rowBudget (vs : Finset V) (f : V → Switch) (r : RowFrame) : ℕ :=
  r.deficit + (∑ i ∈ vs, (f i).deficit) + (2 - (r.outU+r.outV))

def satisfies (vs : Finset V) (b : Bool) (x : V → Bool) : Prop :=
  (∑ i ∈ vs, (x i).toNat) % 2 = b.toNat

namespace Realizes
variable {vs : Finset V} {b : Bool} {f : V → Switch} {r : RowFrame}

/-- If both main links agree at every switch, the residual charge is even. -/
lemma even_budget (hr : Realizes vs b f r) (ho : r.outU+r.outV ≤ 2)
    (hz : ∀ i ∈ vs, (f i).change = 0) : rowBudget vs f r % 2 = 0 := by
  have he : rowCharge vs f r = r.deficit + ∑ i ∈ vs, (f i).deficit := by
    unfold rowCharge
    congr 1
    exact sum_congr rfl fun i hi => by rw [hz i hi,Nat.sub_zero]
  have hp := hr.parity
  rw [he] at hp
  unfold rowBudget
  omega

lemma choose_word (hr : Realizes vs b f r) (hne : vs.Nonempty) (ho : r.outU+r.outV ≤ 2) :
    ∃ x : V → Bool, satisfies vs b x ∧
       (∑ i ∈ vs, (f i).energy (x i)) ≤ rowBudget vs f r := by
  classical
  let y := fun i => (f i).initial
  have hy : (∑ i ∈ vs, (f i).energy (y i)) ≤ rowBudget vs f r := by
    have h := sum_le_sum (s := vs) fun i _ => (f i).change_le
    simp only [y, Switch.base_energy, rowBudget]
    omega
  by_cases hb : satisfies vs b y
  · exact ⟨y,hb,hy⟩
  have hflip : ∀ v ∈ vs, satisfies vs b (Host.flip y v) := by
    intro v hv
    have he : (∑ i ∈ vs.erase v, (Host.flip y v i).toNat) =
        ∑ i ∈ vs.erase v, (y i).toNat := by
      exact sum_congr rfl fun i hi => by simp [Host.flip, (mem_erase.mp hi).1]
    unfold satisfies at *
    rw [← add_sum_erase _ (fun i => (y i).toNat) hv] at hb
    rw [← add_sum_erase _ (fun i => (Host.flip y v i).toNat) hv, he]
    simp only [Host.flip,ite_true]
    cases h : y v <;> cases b <;> simp [h] at hb ⊢ <;> omega
  by_cases hz : ∀ i ∈ vs, (f i).change = 0
  · have hpos : rowBudget vs f r ≠ 0 := by
      intro hzero
      apply hb
      refine hr.correct y ?_ (fun i hi => ⟨hz i hi,rfl⟩)
      have hd : rowCharge vs f r ≤ r.deficit + ∑ i ∈ vs, (f i).deficit :=
        Nat.add_le_add_left (sum_le_sum fun i _ => Nat.sub_le _ _) _
      unfold rowBudget at hzero
      omega
    have he := hr.even_budget ho hz
    obtain ⟨v,hv⟩ := hne
    refine ⟨Host.flip y v,hflip v hv,?_⟩
    rw [← add_sum_erase _ (fun i => (f i).energy (Host.flip y v i)) hv]
    have h0 : (∑ i ∈ vs.erase v, (f i).energy (Host.flip y v i)) = 0 := by
      refine sum_eq_zero ?_
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_erase.mp hi
      simp only [Host.flip,hi',ite_false,y,Switch.base_energy,hz i hi'']
    have := (f v).energy_le (Host.flip y v v)
    omega
  · push Not at hz
    obtain ⟨v,hv,hv'⟩ := hz
    refine ⟨Host.flip y v,hflip v hv,le_trans (le_of_eq ?_) hy⟩
    refine sum_congr rfl ?_
    intro i _
    by_cases hie : i = v
    · subst i
      exact ((f v).free hv' _).trans (f v).base_energy.symm
    · simp [Host.flip,hie]

end Realizes

namespace Route
variable {f : J → Switch} {l : List J} {a b : ℕ}

lemma variation (hr : Route f a l b) (x : J → Bool) :
    tv (l.map x) ≤ (l.map (fun j => (f j).energy (x j))).sum := by
  have h : tv ((decide (a = 0)) :: l.map x) ≤
      (l.map (fun j => (f j).energy (x j))).sum := by
    induction l generalizing a with
    | nil => simp [tv]
    | cons j l ih =>
      obtain ⟨rfl,h'⟩ := hr
      have hh := ih h'
      rw [List.map_cons,List.map_cons,List.sum_cons,Switch.energy,tv]
      change mismatch (f j).initial (x j) + tv (x j :: l.map x) ≤ _
      have htri : tv (x j :: l.map x) ≤ mismatch (x j) (f j).finalBit +
          tv ((f j).finalBit :: l.map x) := by
        cases l.map x with
        | nil => simp [tv]
        | cons i l' =>
          simp only [tv]
          have := mismatch_tri (x j) (f j).finalBit i
          omega
      change tv ((f j).finalBit :: l.map x) ≤ _ at hh
      simp only [Switch.initial] at *
      omega
  refine le_trans ?_ h
  cases l.map x <;> simp [tv]

end Route
end FixedHost
