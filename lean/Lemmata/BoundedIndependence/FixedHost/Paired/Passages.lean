module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Components
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Realize abstract switch paths as lists of cities. Inside a passage
all edges cost one. The bound for several passages allows an arbitrary
edge at every join. Unused padding vertices can each cost one extra.
-/

variable {E X : Type} [DecidableEq E] [DecidableEq X] {P : Pricing X}
  {a b c d : X} {S T : Finset X} {n : ℕ}

def Passage (P : Pricing X) (S : Finset X) (a b : X) : Prop :=
  ∃ l : List X, l.Nodup ∧ l.toFinset = S ∧ ∀ x y u,
    toll P x (l ++ u) y = P.extra x a + toll P b u y

def Cover (P : Pricing X) (S : Finset X) (n : ℕ) : Prop :=
  ∃ l : List X, l.Nodup ∧ l.toFinset = S ∧ ∀ x y, toll P x l y ≤ n+1

lemma append_once {l r : List X} (hl : l.Nodup) (hr : r.Nodup)
    (hs : l.toFinset = S) (ht : r.toFinset = T) (hd : Disjoint S T) :
    (l ++ r).Nodup := by
  subst S T
  refine List.nodup_append.mpr ⟨hl,hr,?_⟩
  intro i hi j hj he
  subst j
  exact disjoint_left.mp hd (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

lemma Passage.join (h : Passage P S a b) (h' : Passage P T c d)
    (hd : Disjoint S T) (he : P.cheap b c) :
    Passage P (S ∪ T) a d := by
  obtain ⟨l,hl,hs,h1⟩ := h
  obtain ⟨r,hr,ht,h2⟩ := h'
  refine ⟨l++r,append_once hl hr hs ht hd,by simp [hs,ht],?_⟩
  intro x y u
  rw [List.append_assoc,h1,h2,show P.extra b c = 0 by simp [Pricing.extra,he],zero_add]

lemma Passage.attach (h : Passage P S a b) (hd : Disjoint S T) (h' : Cover P T n) :
    Cover P (S ∪ T) (n+1) := by
  obtain ⟨l,hl,hs,h1⟩ := h
  obtain ⟨r,hr,ht,h2⟩ := h'
  refine ⟨l++r,append_once hl hr hs ht hd,by simp [hs,ht],?_⟩
  intro x y
  rw [h1]
  have := h2 b y
  unfold Pricing.extra
  split <;> omega

lemma Cover.empty (P : Pricing X) : Cover P ∅ 0 := by
  refine ⟨[],by simp,by simp,?_⟩
  intro x y
  rw [toll_nil]
  unfold Pricing.extra
  split <;> omega

lemma Cover.pad (h : Cover P S n) (hd : Disjoint T S) :
    Cover P (T ∪ S) (n+T.card) := by
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert x T hx ih =>
    rw [disjoint_insert_left] at hd
    have hh : Passage P {x} x x := ⟨[x],by simp,by simp,by intros; rfl⟩
    rw [card_insert_of_notMem hx,insert_union,← singleton_union,← Nat.add_assoc]
    exact hh.attach (by simp [hx,hd.1]) (ih hd.2)

variable [Fintype X]

lemma Cover.close (h : Cover P S n) (hX : 3 ≤ Fintype.card X)
    (hS : S ≠ univ) :
    ∃ C : Circuit X, C.twiceCost P ≤ 2*(Fintype.card X + n + Sᶜ.card) := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show Sᶜ ≠ ∅ from
    fun he => hS (by simpa using congrArg (fun T : Finset X => Tᶜ) he))
  have hd : Disjoint (Sᶜ.erase x) S := disjoint_of_subset_left (erase_subset _ _)
    disjoint_compl_left
  obtain ⟨l,hl,hs,hh⟩ := h.pad hd
  have he : Listing x l := by
    refine ⟨List.nodup_cons.mpr ⟨?_,hl⟩,?_,hX⟩
    · rw [← List.mem_toFinset,hs]
      simp [mem_compl.mp hx]
    · intro y
      rw [List.mem_cons,← List.mem_toFinset,hs]
      by_cases hy : y = x <;> by_cases hy' : y ∈ S <;> simp [hy,hy']
  refine ⟨he.circuit,?_⟩
  rw [he.cost]
  have := hh x x
  have := card_erase_add_one hx
  omega

structure Realizes (M : Matching E) (P : Pricing X) where
  area : E → Finset X
  port : Side E → X
  apart : ∀ {i j}, i ≠ j → Disjoint (area i) (area j)
  path : ∀ a, Passage P (area a.1) (port a) (port (other a))
  join : ∀ {a b}, M.join a b → P.cheap (port a) (port b)

namespace Realizes
variable {M : Matching E} (R : Realizes M P)

omit [Fintype X] [DecidableEq E] in
lemma separate {S T : Finset E} (hd : Disjoint S T) :
    Disjoint (S.biUnion R.area) (T.biUnion R.area) := by
  apply (disjoint_biUnion_left _ _ _).mpr
  intro i hi
  apply (disjoint_biUnion_right _ _ _).mpr
  intro j hj
  apply R.apart
  rintro rfl
  exact disjoint_left.mp hd hi hj

omit [Fintype X] in
lemma passage {S : Finset E} {a b : Side E} (h : M.Trail a b S) :
    Passage P (S.biUnion R.area) (R.port a) (R.port b) := by
  induction h with
  | tile a => rw [singleton_biUnion]; exact R.path a
  | glue _ _ hl hd i j =>
    rw [union_biUnion]
    exact i.join j (R.separate hd) (R.join hl)

variable [Fintype E]

theorem realize {g : ℕ} {f : E → ℕ} (h : M.Charge g f)
    (hX : 3 ≤ Fintype.card X) (hS : univ.biUnion R.area ≠ univ) :
    ∃ (C : Circuit X) (n : ℕ), g*n ≤ ∑ i, f i ∧
      C.twiceCost P ≤ 2*(Fintype.card X + n + (univ.biUnion R.area)ᶜ.card) := by
  have ha : ∀ {S T a b n}, M.Trail a b S → Disjoint S T →
      Cover P (T.biUnion R.area) n → Cover P ((S ∪ T).biUnion R.area) (n+1) := by
    intro S T a b n ht hd h'
    rw [union_biUnion]
    exact (R.passage ht).attach (R.separate hd) h'
  obtain ⟨n,hc,hn⟩ := Matching.assemble h (fun S => Cover P (S.biUnion R.area))
    (by simpa using Cover.empty P) ha univ (fun _ _ _ _ => mem_univ _)
  obtain ⟨C,hC⟩ := hc.close hX hS
  exact ⟨C,n,hn,hC⟩

end Realizes

end FixedHost.Rank.Paired
