module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Lemmata.TspBounds

/-!
The shared row. We record odd edges at the twelve original cities.
The six ties have equal parity at their ends. The nine free bits are
one path edge per rail and one bit per tie. All other bits are forced.
All finite checks in this file reduce in the kernel.
-/

namespace Hamilton.Row
open Finset
abbrev Pair := Bool × Bool
abbrev Bits := Bool × Bool × Bool
abbrev Mask := Pair × Pair × Pair
abbrev Seed := Bits × Bits × Bits

def swap (r : Bool) (x y : Bool) : Pair := if r then (y,x) else (x,y)

def plugs (r x y : Bits) : Mask :=
  (swap r.1 x.1 y.1, swap r.2.1 x.2.1 y.2.1, swap r.2.2 x.2.2 y.2.2)

def orient (a s b : Bool) : Bits := (a, a ^^ b, s)

def encode (x : Bits) : Bool := x.1 ^^ x.2.1 ^^ x.2.2

def step (x : Bits) : Bits := (!x.1, !x.2.1, x.2.2)

def clean (x y z : Bool) : Mask := ((x,!x),(y,!y),(z,z))

theorem clean_word (a s : Bool) (x : Bits) :
    plugs (orient a s (encode x)) x (step x) =
      clean (x.1 ^^ a) (x.2.1 ^^ (a ^^ encode x)) x.2.2 ∧
    ((x.1 ^^ a) ^^ (x.2.1 ^^ (a ^^ encode x)) ^^ x.2.2) = false := by
  revert a s x
  decide +kernel

/-- A finite cost of forty on impossible masks also permits arbitrary erased rows. -/
def price : Mask → ℕ
  | ((false,false),(false,false),(false,false)) => 4
  | ((false,false),(false,false),(true,true)) => 4
  | ((false,false),(false,true),(false,true)) => 3
  | ((false,false),(false,true),(true,false)) => 4
  | ((false,false),(true,false),(false,true)) => 3
  | ((false,false),(true,false),(true,false)) => 4
  | ((false,false),(true,true),(false,false)) => 3
  | ((false,false),(true,true),(true,true)) => 3
  | ((false,true),(false,false),(false,true)) => 4
  | ((false,true),(false,false),(true,false)) => 3
  | ((false,true),(false,true),(false,false)) => 0
  | ((false,true),(false,true),(true,true)) => 2
  | ((false,true),(true,false),(false,false)) => 2
  | ((false,true),(true,false),(true,true)) => 0
  | ((false,true),(true,true),(false,true)) => 3
  | ((false,true),(true,true),(true,false)) => 2
  | ((true,false),(false,false),(false,true)) => 4
  | ((true,false),(false,false),(true,false)) => 3
  | ((true,false),(false,true),(false,false)) => 2
  | ((true,false),(false,true),(true,true)) => 0
  | ((true,false),(true,false),(false,false)) => 0
  | ((true,false),(true,false),(true,true)) => 2
  | ((true,false),(true,true),(false,true)) => 3
  | ((true,false),(true,true),(true,false)) => 2
  | ((true,true),(false,false),(false,false)) => 3
  | ((true,true),(false,false),(true,true)) => 3
  | ((true,true),(false,true),(false,true)) => 2
  | ((true,true),(false,true),(true,false)) => 3
  | ((true,true),(true,false),(false,true)) => 2
  | ((true,true),(true,false),(true,false)) => 3
  | ((true,true),(true,true),(false,false)) => 4
  | ((true,true),(true,true),(true,true)) => 4
  | _ => 40

theorem price_le (m : Mask) : price m ≤ 40 := by revert m; decide +kernel

theorem steady (x y z : Bool) :
    price (clean x y z) = 2 * (x ^^ y ^^ z).toNat := by
  revert x y z
  decide +kernel

/-- The order of ties is 07, 14, 29, 38, 5-10 and 6-11. -/
def tie (u : Seed) : Fin 6 → Bool :=
  fun i => match i.val with
  | 0 => u.2.1.1
  | 1 => u.2.1.2.1
  | 2 => u.2.1.2.2
  | 3 => u.2.2.1
  | 4 => u.2.2.2.1
  | _ => u.2.2.2.2

def rail (u : Seed) : Fin 9 → Bool :=
  let a := u.1.1
  let b := u.1.2.1
  let c := u.1.2.2
  let d := c ^^ tie u 0
  let e := d ^^ tie u 3
  let f := e ^^ tie u 2
  let g := f ^^ tie u 4
  fun i => match i.val with
    | 0 => a
    | 1 => a ^^ tie u 1
    | 2 => b
    | 3 => b ^^ tie u 1
    | 4 => c
    | 5 => d
    | 6 => e
    | 7 => f
    | _ => g

def mask (u : Seed) : Mask :=
  ((rail u 0 ^^ tie u 0, rail u 1 ^^ tie u 2),
   (rail u 2 ^^ tie u 3, rail u 3 ^^ tie u 4),
   (rail u 4 ^^ tie u 5, rail u 8 ^^ tie u 5))

def start (i : Fin 9) : Fin 12 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 6
  | 5 => 7 | 6 => 8 | 7 => 9 | _ => 10

def left (i : Fin 6) : Fin 12 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 6

def right (i : Fin 6) : Fin 12 :=
  match i.val with
  | 0 => 7 | 1 => 4 | 2 => 9 | 3 => 8 | 4 => 10 | _ => 11

def atTie (i : Fin 12) : Fin 6 :=
  match i.val with
  | 0 | 7 => 0 | 1 | 4 => 1 | 2 | 9 => 2 | 3 | 8 => 3
  | 5 | 10 => 4 | _ => 5

def atRail (i : Fin 12) : Fin 9 :=
  match i.val with
  | 0 | 1 => 0 | 2 => 1 | 3 | 4 => 2 | 5 => 3 | 6 | 7 => 4
  | 8 => 5 | 9 => 6 | 10 => 7 | _ => 8

def hole (u : Seed) (i : Fin 12) := !(tie u (atTie i) || rail u (atRail i))

def empty (u : Seed) :=
  (univ.filter fun i => hole u i).card + 2 * (univ.filter fun i => !tie u i).card

/-- In the six exceptional configurations take the component through city 1. -/
def loopCity (u : Seed) (i : Fin 12) : Bool :=
  match i.val with
  | 0 | 7 => rail u 0
  | 1 | 4 => true
  | 2 | 9 => rail u 1
  | 3 | 8 => rail u 2
  | 5 | 10 => rail u 3
  | _ => rail u 4 && rail u 0 && rail u 3 || rail u 4 && !tie u 1

def external (m : Mask) (i : Fin 12) : Bool :=
  match i.val with
  | 0 => m.1.1 | 2 => m.1.2 | 3 => m.2.1.1 | 5 => m.2.1.2
  | 6 => m.2.2.1 | 11 => m.2.2.2 | _ => false

def closed (u : Seed) (f : Fin 12 → Bool) : Prop :=
  (∀ i, rail u i = true → f (start i) = f (start i + 1)) ∧
  (∀ i, tie u i = true → f (left i) = f (right i)) ∧
  (∀ i, f i = true → external (mask u) i = false ∧ hole u i = false)

instance (u : Seed) (f : Fin 12 → Bool) : Decidable (closed u f) := by
  unfold closed
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_certificate (u : Seed) :
    price (mask u) ≤ empty u ∨
    (price (mask u) ≤ empty u + 2 ∧ loopCity u 1 = true ∧ closed u (loopCity u)) := by
  revert u
  decide +kernel

def selected (x y z : Bool) : Seed :=
  ((!x,!y,!z),(true,true,true),(true,true,true))

theorem selected_mask (x y z : Bool) :
    mask (selected x y z) = clean x y z ∧
    (∀ i, tie (selected x y z) i = true) ∧ empty (selected x y z) = 0 := by
  revert x y z
  decide +kernel

end Hamilton.Row
