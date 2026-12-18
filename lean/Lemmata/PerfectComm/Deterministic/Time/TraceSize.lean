module

public import Lemmata.PerfectComm.Deterministic.Time.Trace
public import Lemmata.PerfectComm.Deterministic.Time.Choices

@[expose] public section

/-! Separate bounds for addresses, internal records and leaf data.
No estimate on the work producing the records is used here. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Tree
open Finset Classical
variable {A B C D : Type} {k : ℕ} {b : Bool} {E : Fin k → Finset A}
  {T : Tree A B} {U : Finset A} {v : B} {p : List ℕ}

theorem branch_card (T : Fin k → Tree A B) (L : Fin k → Table C)
    (h : ∀ i, (L i).card ≤ (T i).nodes) :
    (branch L).card ≤ ∑ i, (T i).nodes :=
  card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans (h i))

theorem heads_card (T : Tree A B) : T.heads.card ≤ T.nodes := by
  induction T with
  | done => simp [heads]
  | ask b k E T ih =>
    rw [heads,nodes,add_comm]
    exact (card_insert_le ..).trans (Nat.add_le_add_right (branch_card T _ ih) _)

theorem tips_card (T : Tree A B) : T.tips.card ≤ T.nodes := by
  induction T with
  | done => simp [tips,nodes]
  | ask b k E T ih =>
    rw [tips,nodes]
    exact (branch_card T _ ih).trans (Nat.le_add_left _ _)

def Address (p : List ℕ) (n : ℕ) := p.length ≤ n ∧ ∀ j ∈ p, j < n

theorem Address.mono {m n : ℕ} (h : Address p m) (le : m ≤ n) : Address p n :=
  ⟨h.1.trans le, fun _ hj => (h.2 _ hj).trans_le le⟩

theorem Address.up (b : Bool) (E : Fin k → Finset A) (T : Fin k → Tree A B)
    (i : Fin k) (h : Address p (T i).nodes) :
    Address (i.val::p) (ask b k E T).nodes := by
  have sm := child_lt b E T i
  exact ⟨Nat.succ_le_of_lt (h.1.trans_lt sm),fun j hj => by
    rcases List.mem_cons.mp hj with rfl | m
    · exact i.isLt.trans (arity_lt ..)
    · exact (h.2 _ m).trans sm⟩

theorem head_info (T : Tree A B) {x : List ℕ × Header A} (h : x ∈ T.heads) :
    Address x.1 T.nodes ∧ x.2.2.length ≤ T.nodes := by
  induction T generalizing x with
  | done => simp [heads] at h
  | ask b k E T ih =>
    rw [heads] at h
    rcases mem_insert.mp h with rfl | m
    · exact ⟨⟨Nat.zero_le _,by simp⟩,by simpa using (arity_lt b E T).le⟩
    obtain ⟨i,y,m',rfl⟩ := mem_branch.mp m
    exact ⟨Address.up b E T i (ih i m').1,(ih i m').2.trans (child_lt b E T i).le⟩

theorem tip_info (T : Tree A B) {x : List ℕ × Leaf A B} (h : x ∈ T.tips) :
    Address x.1 T.nodes := by
  induction T generalizing x with
  | done => rw [tips,mem_singleton] at h; rw [h]; exact ⟨Nat.zero_le _,by simp⟩
  | ask b k E T ih =>
    rw [tips] at h
    obtain ⟨i,y,m,rfl⟩ := mem_branch.mp h
    exact Address.up b E T i (ih i m)

end Lemmata.PerfectComm.StabGen.Tree

namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical StabGen.Tree

def tableWidth (n c : ℕ) := n*(n*(n+1)+c+1+1)

def traceWidth (n v d : ℕ) :=
  let c := v*(v+1)
  tableWidth n (1 + n*(c+1) + 1) + tableWidth n (c+d+1) + 1

variable {A B : Type} [Codec A] [Codec B] {m n c d : ℕ}

theorem Size.tableRows {L : Table B} (count : L.card ≤ n)
    (addr : ∀ x ∈ L, Address x.1 n) (val : ∀ x ∈ L, Size x.2 c) :
    Size L (tableWidth n c) := by
  apply Fits.mono _ (Nat.mul_le_mul_right _ count)
  apply Size.set
  intro x hx
  have h := addr x hx
  have p := Size.list (L:=x.1) (n:=n) (fun _ m => Size.nat (h.2 _ m))
  exact Size.pair (p.mono (Nat.mul_le_mul_right _ h.1)) (val x hx)

theorem Size.trace [Fintype A] {T : Tree A B} (h : Size (Finset.univ : Finset A) m)
    (cnt : T.nodes ≤ n) (val : ∀ x ∈ T.tips, Size x.2.2 d) :
    Size T.records (traceWidth n m d) := by
  apply Size.pair
  · apply Size.tableRows ((heads_card T).trans cnt) (fun _ m => (head_info _ m).1.mono cnt)
    intro x hx
    apply Size.pair (Size.bool _ (by decide))
    apply Fits.mono _ (Nat.mul_le_mul_right _ ((head_info _ hx).2.trans cnt))
    exact Size.list (fun _ _ => Size.univ h _)
  · apply Size.tableRows ((tips_card T).trans cnt) (fun _ m => (tip_info _ m).mono cnt)
    intro x hx
    exact Size.pair (Size.univ h _) (val x hx)

variable {I : Type} {s : World I} {x y z : I → ℕ}

theorem Small.tableWidth (h : Small s x) (g : Small s y) :
    Small s (fun i => Time.tableWidth (x i) (y i)) := by
  have k := Small.const s 1
  exact h.mul ((((h.mul (h.add k)).add g).add k).add k)

theorem Small.traceWidth (h : Small s x) (g : Small s y) (l : Small s z) :
    Small s (fun i => Time.traceWidth (x i) (y i) (z i)) := by
  have k := Small.const s 1
  have c := g.mul (g.add k)
  exact ((h.tableWidth ((k.add (h.mul (c.add k))).add k)).add
    (h.tableWidth ((c.add l).add k))).add k

variable {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)] [∀ i, Fintype (α i)]

theorem Known.traceSize (v : Known s (fun i => (univ : Finset (α i))))
    {F : ∀ i, ℕ → Tree (α i) (β i)} (c : Small s x) (d : Small s y) (a : I → ℕ)
    (cnt : ∀ i k, k < a i → (F i k).nodes ≤ x i)
    (val : ∀ i k, k < a i → ∀ e ∈ (F i k).tips, Size e.2.2 (y i)) :
    ∃ b, ∀ i k, k < a i → Size (F i k).records (budget s b i) := by
  obtain ⟨m,hm⟩ := v.short
  obtain ⟨b,hb⟩ := c.traceWidth (Small.budget s m) d
  exact ⟨b,fun i k hk => (Size.trace (hm i) (cnt i k hk) (val i k hk)).mono (hb i)⟩

end Lemmata.PerfectComm.StabGen.Time
