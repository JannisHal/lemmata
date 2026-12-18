module

public import Lemmata.PerfectComm.Deterministic.Time.Machine

@[expose] public section

/-! Uniform resource bounds parameterized by the input exponent.
Refining an input by an element of a generated table does not change
this exponent. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

structure World (I : Type) where
  scale : I → ℕ
  positive : ∀ i, 0 < scale i
  input : I → Word
  bounded : ∃ c : ℕ, ∀ i, Fits (input i) (2^(c*scale i))

variable {I J : Type} {s : World I} {t : World J} {a b d : I → ℕ}

def budget (s : World I) (c : ℕ) (i : I) := 2^(c*s.scale i)
def Small (s : World I) (a : I → ℕ) := ∃ c, ∀ i, a i ≤ budget s c i
def Packed (s : World I) (x : I → Word) := ∃ c, ∀ i, Fits (x i) (budget s c i)
def Seen (s : World I) (x : I → Word) :=
  ∃ p : Prog, ∃ c, ∀ i, Run p (s.input i) (x i) (budget s c i)

def Short (s : World I) {α : I → Type} [∀ i, Codec (α i)] (x : ∀ i, α i) :=
  Packed s (fun i => enc (x i))
def Known (s : World I) {α : I → Type} [∀ i, Codec (α i)] (x : ∀ i, α i) :=
  Seen s (fun i => enc (x i))

def Truth (s : World I) (f : I → Prop) := Known s (fun i => decide (f i))

theorem budget_mono (s : World I) {a b : ℕ} (h : a ≤ b) (i : I) : budget s a i ≤ budget s b i :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

theorem budget_pos (s : World I) (b : ℕ) (i : I) : 0 < budget s b i := by
  unfold budget; positivity

theorem budget_mul (s : World I) (a b : ℕ) (i : I) :
    budget s a i * budget s b i = budget s (a+b) i := by
  unfold budget
  rw [← pow_add,Nat.add_mul]

theorem budget_ge (s : World I) (a : ℕ) (i : I) : a ≤ budget s a i :=
  (Nat.lt_two_pow_self (n:=a)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (s.positive i)))

namespace Small

theorem budget (s : World I) (c : ℕ) : Small s (Time.budget s c) := ⟨c,fun _ => le_rfl⟩

theorem const (s : World I) (c : ℕ) : Small s (fun _ => c) := ⟨c,budget_ge s c⟩

theorem scale (s : World I) : Small s s.scale :=
  ⟨1,fun i => by simpa [Time.budget] using (Nat.lt_two_pow_self (n:=s.scale i)).le⟩

theorem mono (h : Small s b) (le : ∀ i, a i ≤ b i) : Small s a := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => (le i).trans (hc i)⟩

theorem add (h : Small s a) (g : Small s b) : Small s (fun i => a i+b i) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d+1,fun i => ?_⟩
  have x := (hc i).trans (budget_mono s (Nat.le_add_right _ d) i)
  have y := (hd i).trans (budget_mono s (Nat.le_add_left _ c) i)
  rw [← budget_mul]
  have two : 2 ≤ Time.budget s 1 i :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by decide)
      (by simpa using (show 1 ≤ s.scale i from s.positive i) : 1 ≤ 1*s.scale i))
  exact (Nat.add_le_add x y).trans ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ two))

theorem mul (h : Small s a) (g : Small s b) : Small s (fun i => a i*b i) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  exact ⟨c+d,fun i => (Nat.mul_le_mul (hc i) (hd i)).trans_eq (budget_mul ..)⟩

theorem pow (h : Small s a) (n : ℕ) : Small s (fun i => a i ^ n) := by
  induction n with
  | zero => simpa using const s 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem fee (h : Small s a) : Small s (fun i => Time.fee (a i)) :=
  (h.add (const _ 2)).pow 16

theorem reindex (h : Small s a) {f : J → I} (eq : ∀ j, t.scale j = s.scale (f j)) :
    Small t (fun j => a (f j)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun j => by simpa only [Time.budget,eq] using hc (f j)⟩

theorem big (s : World I) (c : ℕ) {a : I → ℕ} (le : ∀ i, a i ≤ c*s.scale i) :
    Small s (fun i => 2^(a i)) := ⟨c,fun i => Nat.pow_le_pow_right (by decide) (le i)⟩

end Small

variable {x y : I → Word} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i}

namespace Packed

theorem of_small (ha : Small s a) (h : ∀ i, Fits (x i) (a i)) : Packed s x := by
  obtain ⟨c,hc⟩ := ha
  exact ⟨c,fun i => (h i).mono (hc i)⟩

theorem input (s : World I) : Packed s s.input := s.bounded

theorem length (h : Packed s x) : Small s (fun i => (x i).length) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => (hc i).1⟩

theorem pair (h : Packed s x) (g : Packed s y) : Packed s (fun i => Word.pair (x i) (y i)) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  exact of_small (((Small.budget s c).add (Small.budget s d)).add (Small.const _ 1))
    (fun i => (hc i).pair (hd i))

theorem reindex (h : Packed s x) {f : J → I} (eq : ∀ j, t.scale j = s.scale (f j)) :
    Packed t (fun j => x (f j)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun j => by simpa only [budget,eq] using hc (f j)⟩

end Packed

namespace Short

theorem of_small (ha : Small s a) (h : ∀ i, Size (u i) (a i)) : Short s u :=
  Packed.of_small ha h

theorem pair (h : Short s u) (g : Short s v) : Short s (fun i => (u i,v i)) :=
  Packed.pair h g

theorem nat (h : Small s a) : Short s a :=
  of_small (h.add (Small.const _ 1)) fun _ =>
    Fits.cell ((Bits.nat_small _).mono (Nat.le_succ _)) (Nat.succ_pos _)

theorem bool (s : World I) (f : I → Bool) : Short s f := by
  apply of_small (Small.const s 1)
  intro i
  rw [Size,Codec.enc_bool]
  split
  · exact Fits.cell (Bits.one _) (by decide)
  · exact Fits.cell (Bits.zero _) (by decide)

theorem real {f : I → ℝ} (ha : Small s a) (h : ∀ i, Bits (f i) (a i)) : Short s f :=
  of_small (ha.add (Small.const _ 1)) fun i =>
    Fits.cell ((h i).mono (Nat.le_succ _)) (Nat.succ_pos _)

theorem reindex (h : Short s u) {f : J → I} (eq : ∀ j, t.scale j = s.scale (f j)) :
    Short t (fun j => u (f j)) := Packed.reindex h eq

end Short

end Lemmata.PerfectComm.StabGen.Time
