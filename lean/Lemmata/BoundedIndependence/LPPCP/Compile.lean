module

public import Lemmata.BoundedIndependence.LPPCP.Circuit

/-! Compiling arbitrary nonadaptive q-query predicates to fixed-size NAND tests.
For each q > 0 a single finite program computes *all* q-bit truth tables, so the
gate count depends only on q. Only the input wiring and the output gate change. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {q M p K : ℕ}

structure LocalTest (M p q : ℕ) where
  addr : Fin q → Fin M ⊕ Fin p
  accept : Cube q → Bool

def LocalTest.bits (T : LocalTest M p q) (z : Cube M) (π : Cube p) : Cube q :=
  fun i => Sum.elim z π (T.addr i)

def LocalTest.reject (T : LocalTest M p q) (z : Cube M) (π : Cube p) := !(T.accept (T.bits z π))

namespace Compiler
abbrev Table (q : ℕ) := Cube q → Bool

def nand (f g : Table q) : Table q := fun z => !(f z && g z)

/-- Functional completeness via conjunctions of literals and exclusion of each
falsifying assignment. -/
lemma complete (hq : 0 < q) (P : Table q → Prop) (inputs : ∀ i, P (fun z => z i))
    (step : ∀ f g, P f → P g → P (nand f g)) (f : Table q) : P f := by
  have neg (g : Table q) (hg : P g) : P (fun z => !g z) := by
    have h := step _ _ hg hg; unfold nand at h; simpa using h
  have one : P (fun _ => true) := by
    have hi := inputs ⟨0,hq⟩
    have h := step _ _ hi (neg _ hi); unfold nand at h; simpa using h
  have all {α : Type} (S : Finset α) (F : α → Table q) (hF : ∀ i ∈ S, P (F i)) :
      ∃ g, P g ∧ ∀ z, g z = true ↔ ∀ i ∈ S, F i z = true := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨_,one,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨g,hg,he⟩ := ih (fun j hj => hF j (mem_insert_of_mem hj))
      refine ⟨_,neg _ (step _ _ (hF i (mem_insert_self ..)) hg),?_⟩
      simp [nand,he]
  have point (x : Cube q) : ∃ g, P g ∧ ∀ z, g z = true ↔ z ≠ x := by
    let F : Fin q → Table q := fun i z => if x i then z i else !(z i)
    have hF (i : Fin q) : P (F i) := by
      cases h : x i
      · simpa [F,h] using neg _ (inputs i)
      · simpa [F,h] using inputs i
    obtain ⟨g,hg,he⟩ := all univ F (fun i _ => hF i)
    have h (z) : g z = true ↔ z = x := by
      rw [he,funext_iff]; simp only [mem_univ,forall_const]
      apply forall_congr'; intro i; unfold F; cases x i <;> simp
    exact ⟨_,neg _ hg,fun z => by simpa using not_congr (h z)⟩
  choose G hG h using point
  obtain ⟨g,hg,he⟩ := all (univ.filter fun x => f x = false) G (fun x _ => hG x)
  have heq : g = f := by
    funext z; apply Bool.eq_iff_iff.mpr; rw [he]
    constructor
    · intro hz; cases hf : f z with
      | true => rfl
      | false => exact ((h z z).mp (hz z (by simp [hf])) rfl).elim
    · intro hz x hx; apply (h x z).mpr
      intro e; subst x; simp [hz] at hx
  exact heq ▸ hg

/-- A straight-line program records the truth function at each gate. -/
def available (g : ℕ → Table q) (i : ℕ) (f : Table q) :=
  (∃ j, f = fun z => z j) ∨ f ∈ (range i).image g

def Valid (g : ℕ → Table q) (k : ℕ) := ∀ i < k,
  ∃ a b, available g i a ∧ available g i b ∧ g i = nand a b

private lemma append {g : ℕ → Table q} (hg : Valid g K) {a b : Table q}
    (ha : available g K a) (hb : available g K b) :
    ∃ g', Valid g' (K+1) ∧ (range (K+1)).image g' = insert (nand a b) ((range K).image g) := by
  let g' := fun i => if i < K then g i else nand a b
  have he (i) (hi : i ≤ K) : (range i).image g' = (range i).image g :=
    image_congr (fun j hj => ite_eq_left ((mem_range.mp hj).trans_le hi))
  refine ⟨g',?_,by rw [range_add_one,image_insert,he _ le_rfl]; simp [g']⟩
  intro i hi
  rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|h
  · unfold available at *; rw [he _ le_rfl]; exact ⟨a,b,ha,hb,by simp [g']⟩
  · unfold available; rw [he _ h.le,show g' i = g i from ite_eq_left h]; exact hg i h

/-- Choose a program with the maximum number of distinct gate functions. It must
be closed under adding one NAND gate, so no truth table is missing. -/
theorem universal (hq : 0 < q) : ∃ (k : ℕ) (g : ℕ → Table q),
    Valid g k ∧ ∀ f, f ∈ (range k).image g := by
  classical
  let S := univ.filter (fun F : Finset (Table q) => ∃ k g, Valid g k ∧ (range k).image g = F)
  have hs : ∅ ∈ S := mem_filter.mpr ⟨mem_univ _,0,fun _ _ => false,by simp [Valid],by simp⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image S Finset.card ⟨_,hs⟩
  obtain ⟨k,g,hg,rfl⟩ := (mem_filter.mp hF).2
  have step (a b) (ha : available g k a) (hb : available g k b) : nand a b ∈ (range k).image g := by
    obtain ⟨g',hg',he⟩ := append hg ha hb
    have h := hmax _ (mem_filter.mpr ⟨mem_univ _,k+1,g',hg',he⟩)
    by_contra hn; rw [card_insert_of_notMem hn] at h; omega
  refine ⟨k,g,hg,complete hq (fun f => f ∈ (range k).image g) ?_
    (fun a b ha hb => step a b (.inr ha) (.inr hb))⟩
  intro i
  have hi : available g k (fun z => z i) := .inl ⟨i,rfl⟩
  have h := step _ _ hi hi
  have h' := step _ _ (.inr h) (.inr h); unfold nand at h'; simpa using h'

private lemma wire (T : LocalTest M p q) (g : ℕ → Table q) {i : ℕ} {f : Table q}
    (hf : available g i f) : ∃ w : Wire M p i, ∀ z π,
      w.read z π (fun j => g j.val (T.bits z π)) = f (T.bits z π) := by
  rcases hf with ⟨j,rfl⟩|h
  · cases e : T.addr j with
    | inl l => exact ⟨.input l, by simp [Wire.read,LocalTest.bits,e]⟩
    | inr l => exact ⟨.proof l, by simp [Wire.read,LocalTest.bits,e]⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨.gate ⟨j,mem_range.mp hj⟩,fun _ _ => rfl⟩

/-- Uniform compilation: `K` is chosen before the input length, proof length,
addresses and truth table. -/
theorem compile (hq : 0 < q) : ∃ K : ℕ, ∀ {M p : ℕ} (T : LocalTest M p q),
    ∃ C : Circuit M p K, ∀ z π, C.reject z π = T.reject z π := by
  obtain ⟨k,g,hg,hout⟩ := universal hq
  refine ⟨k,?_⟩
  intro M p T
  have gate (i : Fin k) : ∃ l r : Wire M p i.val, ∀ z π,
      let tr := fun j : Fin i.val => g j.val (T.bits z π)
      (!(l.read z π tr && r.read z π tr)) = g i.val (T.bits z π) := by
    obtain ⟨a,b,ha,hb,he⟩ := hg i.val i.isLt
    obtain ⟨l,hl⟩ := wire T g ha
    obtain ⟨r,hr⟩ := wire T g hb
    exact ⟨l,r,fun z π => by dsimp; rw [hl,hr,he]; rfl⟩
  choose l r he using gate
  obtain ⟨i,hi,ho⟩ := mem_image.mp (hout T.accept)
  let C : Circuit M p k := ⟨l,r,⟨i,mem_range.mp hi⟩⟩
  refine ⟨C,?_⟩; intro z π
  let tr := fun j : Fin k => g j.val (T.bits z π)
  have ht : tr = C.trace z π := by
    apply C.trace_unique; intro j
    have h : C.next z π j (fun i => tr ⟨i.val,i.isLt.trans j.isLt⟩) = tr j := he j z π
    rw [Circuit.fail,h,Bool.xor_self]
  rw [Circuit.reject,← ht,LocalTest.reject,← ho]
end Compiler
end LPPCP
