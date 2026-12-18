module

public import Lemmata.PerfectComm.Deterministic.Menu

@[expose] public section

/-! Public deletion trees. At each internal node the owner has a short
menu of possible exclusions. Every private clique of that owner must
avoid at least one exclusion. The postcondition is enforced on *every*
path, including paths that no private pair can realize. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted

variable {α β γ : Type} {G : SimpleGraph α} {U V : Finset α}
  {m n k a c : ℕ} {P Q : Finset α → β → Prop} {R : Finset α → γ → Prop}

/-- An internal node has a numbered list of branches. The label of a
branch is the set to exclude. Leaves carry the remaining vertices and
a public result used to continue the construction. -/
inductive Tree (α β : Type) where
  | done (U : Finset α) (v : β)
  | ask (f : Bool) (k : ℕ) (D : Fin k → Finset α) (child : Fin k → Tree α β)

namespace Tree

def bind : Tree α β → (Finset α → β → Tree α γ) → Tree α γ
  | done V x,F => F V x
  | ask f k D T,F => ask f k D (fun i => (T i).bind F)

def leaves : Tree α β → ℕ
  | done _ _ => 1
  | ask _ _ _ T => ∑ i, (T i).leaves

def nodes : Tree α β → ℕ
  | done _ _ => 1
  | ask _ _ _ T => 1 + ∑ i, (T i).nodes

def height : Tree α β → ℕ
  | done _ _ => 0
  | ask _ _ _ T => 1 + univ.sup fun i => (T i).height

def nth [Labels β] (L : Finset β) (i : Fin L.card) : β :=
  letI : LinearOrder β := Labels.order
  L.orderEmbOfFin rfl i

theorem nth_mem [Labels β] (L : Finset β) (i : Fin L.card) : nth L i ∈ L := by
  let _ : LinearOrder β := Labels.order
  exact L.orderEmbOfFin_mem rfl i

theorem nth_surj [Labels β] {L : Finset β} {v : β} (hv : v ∈ L) :
    ∃ i, nth L i = v := by
  let _ : LinearOrder β := Labels.order
  exact (show v ∈ Set.range (L.orderEmbOfFin rfl) by rw [range_orderEmbOfFin]; exact hv)

/-- A single public message drawn from a supplied finite table. -/
def send [Labels β] (U : Finset α) (f : Bool) (L : Finset β) (drop : β → Finset α) :
    Tree α β :=
  let D := fun i => drop (nth L i)
  ask f L.card D (fun i => done (U \ D i) (nth L i))

end Tree

def Avoid (G : SimpleGraph α) (f : Bool) (D : Fin k → Finset α) :=
  ∀ K : Finset α, (color G f).IsClique (K : Set α) → ∃ i, Disjoint K (D i)

/-- The bit account charges at least one bit even at unary nodes. -/
inductive Checked (G : SimpleGraph α) :
    Finset α → ℕ → Tree α β → (Finset α → β → Prop) → Prop where
  | done {V : Finset α} {v : β} {P : Finset α → β → Prop} {c : ℕ}
      (ok : P V v) : Checked G V c (.done V v) P
  | ask {V : Finset α} {P : Finset α → β → Prop} {f : Bool} {k a b c : ℕ}
      {D : Fin k → Finset α} {T : Fin k → Tree α β}
      (pos : 0 < a) (len : k ≤ 2^a) (budget : a+b ≤ c) (safe : Avoid G f D)
      (steps : ∀ i, Checked G (V \ D i) b (T i) P) : Checked G V c (.ask f k D T) P

namespace Checked
variable {T : Tree α β}

theorem mono (h : Checked G V m T P) (cost : m ≤ n)
    (imp : ∀ U, U ⊆ V → ∀ v, P U v → Q U v) : Checked G V n T Q := by
  induction h generalizing n with
  | done h => exact .done (imp _ le_rfl _ h)
  | ask pos len bd safe _ ih =>
    exact .ask pos len (bd.trans cost) safe
      fun i => ih i le_rfl fun U sub => imp U (sub.trans sdiff_subset)

theorem pad (h : Checked G V m T P) (cost : m ≤ n) : Checked G V n T P :=
  h.mono cost fun _ _ _ => id

theorem bind (h : Checked G V m T P) {F : Finset α → β → Tree α γ}
    (next : ∀ U, U ⊆ V → ∀ x, P U x → Checked G U n (F U x) R) :
    Checked G V (m+n) (T.bind F) R := by
  induction h with
  | done h => exact (next _ le_rfl _ h).pad (Nat.le_add_left ..)
  | @ask V P f k a b c D T pos len bd safe _ ih =>
    rw [Tree.bind]
    exact .ask pos len (b:=b+n) (by omega) safe fun i =>
      ih i (fun U sub => next _ (sub.trans sdiff_subset))

theorem thenDo (h : Checked G V m T P) {F : Finset α → β → Tree α γ}
    (cost : m+n ≤ c)
    (next : ∀ U, U ⊆ V → ∀ x, P U x → Checked G U n (F U x) R) :
    Checked G V c (T.bind F) R := (h.bind next).pad cost

theorem send [Labels β] {f : Bool} {L : Finset β} {drop : β → Finset α}
    (pos : 0 < a) (len : L.card ≤ 2^a)
    (safe : ∀ K : Finset α, (color G f).IsClique (K : Set α) →
      ∃ v ∈ L, Disjoint K (drop v))
    (ok : ∀ v ∈ L, P (V \ drop v) v) :
    Checked G V a (Tree.send V f L drop) P := by
  apply Checked.ask pos len (b:=0) le_rfl
  · intro K cl
    obtain ⟨v,hv,avoid⟩ := safe K cl
    obtain ⟨i,rfl⟩ := Tree.nth_surj hv
    exact ⟨i,avoid⟩
  · exact fun i => .done (ok _ (Tree.nth_mem _ i))

theorem size (h : Checked G V m T P) :
    T.height ≤ m ∧ 1 ≤ T.leaves ∧ T.leaves ≤ 2^m ∧ T.nodes ≤ (m+1)*2^m := by
  induction h with
  | done =>
    simp only [Tree.height,Tree.leaves,Tree.nodes]
    exact ⟨Nat.zero_le _,le_rfl,Nat.succ_le_of_lt (by positivity),Nat.succ_le_of_lt (by positivity)⟩
  | @ask V P f k a b c D T pos len bd safe _ ih =>
    simp only [Tree.height,Tree.leaves,Tree.nodes]
    have height : univ.sup (fun i => (T i).height) ≤ b := Finset.sup_le fun i _ => (ih i).1
    have cl : (color G f).IsClique ((∅ : Finset α) : Set α) := by
      intro _ hx
      simp at hx
    obtain ⟨i,_⟩ := safe _ cl
    have cap : k*2^b ≤ 2^c :=
      (Nat.mul_le_mul_right _ len).trans ((pow_add 2 a b).symm.le.trans (Nat.pow_le_pow_right (by decide) bd))
    refine ⟨by omega,(ih i).2.1.trans (single_le_sum (f:=fun i => (T i).leaves)
      (fun _ _ => Nat.zero_le _) (mem_univ i)),?_,?_⟩
    · have h := sum_le_sum (s:=univ) (fun j _ => (ih j).2.2.1)
      simpa using h.trans (by simpa using cap : (∑ _ : Fin k, 2^b) ≤ 2^c)
    · have h : (∑ j, (T j).nodes) ≤ k * ((b+1)*2^b) := by
        simpa using sum_le_sum (s:=univ) (fun j _ => (ih j).2.2.2)
      rw [mul_left_comm] at h
      have lo := h.trans (Nat.mul_le_mul_left _ cap)
      have mid := lo.trans (Nat.mul_le_mul_right _ (by omega : b+1 ≤ c))
      rw [Nat.add_mul,one_mul]
      have hp : (0:ℕ) < 2^c := by positivity
      omega

end Checked

theorem send_cover [Labels α] {f : Bool} {L : Finset (Finset α)}
    {A : Finset α} {p : Finset α → Prop}
    (h : Menu (color G f) p A k L) (pos : 0 < a) (len : k ≤ 2^a)
    (Q' : Finset α → Finset α → Prop) (ok : ∀ B, p B → Q' (V \ (A \ B)) B) :
    Checked G V a (Tree.send V f L (fun B => A \ B)) Q' := by
  refine Checked.send pos (h.size.trans len) ?_ (fun B hb => ok B (h.good B hb))
  intro K cl
  obtain ⟨B,hb,hit⟩ := h.hit K cl
  exact ⟨B,hb,disjoint_left.mpr fun x hx h =>
    (mem_sdiff.mp h).2 (hit (mem_inter.mpr ⟨hx,(mem_sdiff.mp h).1⟩))⟩

end Lemmata.PerfectComm.StabGen
