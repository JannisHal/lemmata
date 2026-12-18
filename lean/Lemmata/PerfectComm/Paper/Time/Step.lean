module

public import Lemmata.PerfectComm.Paper.Det.Build
public import Lemmata.PerfectComm.Paper.CutTime

@[expose] public section

/-! An iterative implementation of the initial stage with the original two stopping conditions. -/
noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm.Iterated hiding width
open Paper

variable {I J : Type} {s : World I} {t : World J} {f : J → I}
  {a b k n m : I → ℕ} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {U V X Y D : ∀ i, Finset (α i)}
  {L : ∀ i, Finset (Finset (α i))} {μ ν : ∀ i, α i → ℝ} {r q : I → ℝ}
  {e : I → Bool} {l : ∀ i, Logbook (α i)} {R : ∀ i, α i → Finset ℕ}
  {C : I → Slot} {P : I → Plan}

open Paper (width sparsity)
variable {A : Type} [Fintype A] [Codec A] (F : SimpleGraph A)

namespace First
variable (w : A → ℝ) (W : ℝ) (u E : ℕ) (V : Finset A) (l : Logbook A)

def step : Tree A (Logbook A) :=
  let z := Paper.weight w 1 (u+20) l
  if W/2^u < Weighted.mass z V then
    let c := Cut.find F z V
    let f := c.2.1
    let T := c.2.2.1 ∩ V
    let Y := c.2.2.2 ∩ V
    if c.1 then
      (Paper.Base.pair V f T Y).bind fun Z _ => .done Z l
    else
      let H := color F f
      let q := Weighted.mass z V / 2^(E+(u+20))
      (Index.query H f V T z (Weighted.mass z V) (E+(u+20)) 20).bind fun Z _ =>
        .done Z ((f,StabGen.High.cold H z T q)::l)
  else .done V l

def prefixTree : ℕ → Finset A → Logbook A → Tree A (Logbook A)
  | 0,Z,s => .done Z s
  | i+1,Z,s => (step F w W u E Z s).bind (prefixTree i)

omit [Fintype A] [Codec A] in
def endStep (V : Finset A) (l : Logbook A) : Tree A (Paper.Report A) :=
  .done V (∅,clip V l)

theorem succ (n : ℕ) : prefixTree F w W u E (n+1) V l =
    (prefixTree F w W u E n V l).bind (step F w W u E) := by
  induction n generalizing V l with
  | zero =>
    rw [prefixTree,prefixTree,Tree.bind]
    exact Tree.bind_done _
  | succ n ih =>
    rw [prefixTree.eq_2,prefixTree.eq_2,Tree.bind_assoc]
    exact congrArg _ (funext fun X => funext (ih X))

theorem eq (n : ℕ) : Paper.Base.walk F w W u E n V l =
    (prefixTree F w W u E n V l).bind endStep := by
  induction n generalizing V l with
  | zero => rfl
  | succ n ih =>
    rw [Paper.Base.walk,prefixTree.eq_2,Tree.bind_assoc]
    simp only [← ih,step]
    split
    · split <;> simp only [Tree.bind_assoc,Tree.bind]
    · rw [Tree.bind]
      -- Further unused iterations leave a stopped run unchanged.
      rename_i stop
      clear ih
      cases n with
      | zero => rfl
      | succ n =>
        rw [Paper.Base.walk]
        dsimp only
        rw [ite_eq_right stop]

omit [Fintype A] [Codec A] in
lemma length_bind {B : Type} {T : Tree A B} {r : Logbook A}
    {x : List ℕ × Tree.Leaf A (Logbook A)}
    (hx : x ∈ (T.bind (fun Z _ => .done Z r)).tips) : x.2.2.length = r.length := by
  obtain ⟨y,_,z,hz,rfl⟩ := Tree.tip_bind hx
  rw [Tree.tips,mem_singleton] at hz
  rw [hz]; rfl

theorem step_length {x : List ℕ × Tree.Leaf A (Logbook A)}
    (hx : x ∈ (step F w W u E V l).tips) : x.2.2.length ≤ l.length + 1 := by
  unfold step at hx
  dsimp only at hx
  split at hx
  · generalize Cut.find F (Paper.weight w 1 (u+20) l) V = c at hx
    split at hx
    · exact (length_bind hx).le.trans (Nat.le_succ _)
    · generalize Index.query (color F c.2.1) c.2.1 V (c.2.2.1 ∩ V)
        (Paper.weight w 1 (u+20) l) (Weighted.mass (Paper.weight w 1 (u+20) l) V)
        (E+(u+20)) 20 = T at hx
      exact (length_bind hx).le
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact Nat.le_succ _

theorem length (n : ℕ) {x : List ℕ × Tree.Leaf A (Logbook A)}
    (hx : x ∈ (prefixTree F w W u E n V l).tips) : x.2.2.length ≤ l.length + n := by
  induction n generalizing x with
  | zero =>
    rw [prefixTree,Tree.tips,mem_singleton] at hx
    rw [hx]; exact le_rfl
  | succ n ih =>
    rw [succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Tree.tip_bind hx
    exact (step_length _ _ _ _ _ _ _ hz).trans (Nat.succ_le_succ (ih hy))
end First

end Lemmata.PerfectComm.StabGen.Time
