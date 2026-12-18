module

public import Lemmata.PerfectComm.Deterministic.Time.Width

@[expose] public section

/-! A rational interpreter with a deterministic work counter. The
counter charges a conservative polynomial for variable-size elementary
operations. A table loop reserves the largest body cost for every
iteration. Packet width dominates the number of records in a frame. -/

namespace Lemmata.PerfectComm.StabGen.Time
open Finset

abbrev Execution := Tape × ℕ

def maximumWork (L : List Execution) := L.foldr (fun r b => max r.2 b) 0

def steps (F : Tape → Execution) (e x : Tape) : ℕ → Execution
  | 0 => (x,0)
  | i+1 =>
    let prev := steps F e x i
    let r := F (Tape.pair e (Tape.pair (Tape.nat i) prev.1))
    (r.1, max prev.2 r.2)

def Prog.execute : Prog → Tape → Execution
  | .atom o => fun x =>
    let y := Tape.apply o x
    (y,fee (max x.width y.width))
  | .seq p q => fun x =>
    let y := p.execute x
    let z := q.execute y.1
    (z.1,y.2+z.2+1)
  | .pair p q => fun x =>
    let y := p.execute x
    let z := q.execute x
    (Tape.pair y.1 z.1,fee (y.2+z.2))
  | .cond p q r => fun x =>
    let test := p.execute x
    let y := if test.1 = Tape.bool true then q.execute x else r.execute x
    (y.1,test.2+y.2+1)
  | .each p => fun x =>
    let L := x.right.parse.map fun y => p.execute (Tape.pair x.left y)
    (Tape.frame (L.map Prod.fst),fee (x.width + maximumWork L))
  | .loop p => fun x =>
    let n := ⌊x.right.left.head⌋₊
    let y := steps p.execute x.left x.right.right n
    (y.1,fee (x.width+y.2+n))

theorem fee_mono : Monotone fee := fun _ _ h => Nat.pow_le_pow_left (Nat.add_le_add_right h _) _

theorem maximumWork_le {L : List Execution} {n : ℕ} (h : ∀ r ∈ L, r.2 ≤ n) :
    maximumWork L ≤ n := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons r L ih =>
    exact max_le (h r (List.mem_cons_self ..))
      (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem execute_each {p : Prog} {u : Tape} {L : List Word} {e : Word} {f : Word → Word}
    {a b : ℕ} (src : Fits (Word.pair e (Word.frame L)) a)
    (eq : u.read = Word.pair e (Word.frame L))
    (body : ∀ x ∈ L, ∀ v : Tape, v.read = Word.pair e x →
      (p.execute v).1.read = f x ∧ (p.execute v).2 ≤ b) :
    ((Prog.each p).execute u).1.read = Word.frame (L.map f) ∧
    ((Prog.each p).execute u).2 ≤ fee (a+b) := by
  have E : u.left.read = e := by simp [eq]
  have M : u.right.parse.map Tape.read = L := by
    rw [← Tape.read_parse,Tape.read_right,eq,Word.right_pair,Word.parse_frame]
  let F := fun x => p.execute (Tape.pair u.left x)
  have aux (x) (hx : x ∈ u.right.parse) :
      (F x).1.read = f x.read ∧ (F x).2 ≤ b :=
    body _ (M ▸ List.mem_map_of_mem hx) _ (by rw [Tape.read_pair,E])
  simp only [Prog.execute,Tape.read_frame]
  constructor
  · rw [← M]
    simp only [List.map_map]
    exact congrArg Word.frame (List.map_congr_left (fun x hx => (aux x hx).1))
  · apply fee_mono
    apply Nat.add_le_add (Tape.width_le.mpr (eq.symm ▸ src))
    apply maximumWork_le
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact (aux x hx).2

theorem execute_loop {p : Prog} {u : Tape} {e : Word} {f : ℕ → Word} {a b n : ℕ}
    (src : Fits (Word.pair e (Word.pair (enc n) (f 0))) a)
    (eq : u.read = Word.pair e (Word.pair (enc n) (f 0)))
    (body : ∀ i < n, ∀ v : Tape, v.read = Word.pair e (Word.pair (enc i) (f i)) →
      (p.execute v).1.read = f (i+1) ∧ (p.execute v).2 ≤ b) :
    ((Prog.loop p).execute u).1.read = f n ∧ ((Prog.loop p).execute u).2 ≤ fee (a+b+n) := by
  have E : u.left.read = e := by simp [eq]
  have N : ⌊u.right.left.head⌋₊ = n := by
    rw [← Tape.floor_head,Tape.read_left,Tape.read_right,eq]
    simp
  let R := steps p.execute u.left u.right.right
  have aux (i : ℕ) (hi : i ≤ n) : (R i).1.read = f i ∧ (R i).2 ≤ b := by
    induction i with
    | zero => exact ⟨show u.right.right.read = _ by simp [eq],Nat.zero_le _⟩
    | succ i ih =>
      have prev := ih (by omega)
      have next := body i hi (Tape.pair u.left (Tape.pair (Tape.nat i) (R i).1))
        (by rw [Tape.read_pair,E,Tape.read_pair,Tape.read_nat,prev.1])
      exact ⟨next.1,max_le prev.2 next.2⟩
  simp only [Prog.execute,N]
  exact ⟨(aux n le_rfl).1,fee_mono (Nat.add_le_add_right
    (Nat.add_le_add (Tape.width_le.mpr (eq.symm ▸ src)) (aux n le_rfl).2) _)⟩

theorem Run.execute {p : Prog} {x y : Word} {a : ℕ} (h : Run p x y a) (u : Tape)
    (eq : u.read = x) : (p.execute u).1.read = y ∧ (p.execute u).2 ≤ a := by
  induction h generalizing u with
  | @atom o x b t source target cost =>
    have out := (Tape.read_apply o u).trans (congrArg _ eq)
    exact ⟨out,(fee_mono (max_le (Tape.width_le.mpr (eq.symm ▸ source))
      (Tape.width_le.mpr (out.symm ▸ target)))).trans cost⟩
  | seq _ _ cost l r =>
    obtain ⟨x,a⟩ := l u eq
    obtain ⟨y,b⟩ := r _ x
    exact ⟨y,(Nat.add_le_add_right (Nat.add_le_add a b) _).trans cost⟩
  | pair _ _ cost l r =>
    obtain ⟨x,a⟩ := l u eq
    obtain ⟨y,b⟩ := r u eq
    exact ⟨(Tape.read_pair ..).trans (congrArg₂ Word.pair x y),
      (fee_mono (Nat.add_le_add a b)).trans cost⟩
  | @cond p q r x y s a b t _ _ cost test branch =>
    obtain ⟨out,le⟩ := test u eq
    have H := branch u eq
    have e := Tape.read_inj (out.trans (Tape.read_bool s).symm)
    have goal := And.intro H.1 ((Nat.add_le_add_right (Nat.add_le_add le H.2) _).trans cost)
    cases s <;> simpa [Prog.execute,e,Tape.bool] using goal
  | each src _ cost body =>
    have res := execute_each src eq body
    exact ⟨res.1,res.2.trans cost⟩
  | loop src _ cost body =>
    have res := execute_loop src eq body
    exact ⟨res.1,res.2.trans cost⟩

end Lemmata.PerfectComm.StabGen.Time
