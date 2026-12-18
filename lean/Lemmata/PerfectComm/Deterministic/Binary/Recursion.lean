module

public import Lemmata.PerfectComm.Deterministic.Binary.Natural

@[expose] public section

/-! Synchronized digit recursion. At iteration j we have the value
of F on the j most significant bits of both padded operands. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

theorem drop_mark (n k : ℕ) : (mark n).drop k = mark (n-k) := by
  simp [mark]

theorem part_line {j n : ℕ} (hj : j < n) (x : ℕ) :
    Nat.bit (part x (n-(j+1))).bodd (part x (n-j)) = part x (n-(j+1)) := by
  rw [show n-j=n-(j+1)+1 by omega,part_succ,Nat.bit_bodd_div2]

namespace Can

theorem subCount (h : Can s (fun i => mark (a i))) (k : Can s (fun i => mark (b i))) :
    Can s (fun i => mark (a i-b i)) := (h.drop k).congr (fun _ => drop_mark ..)

theorem bigEndian (h : Can s a) (k : Can s b) (F : I → ℕ → ℕ → α)
    (init : Can s (fun i => F i 0 0)) (c : Small s.base d)
    (bound : ∀ i x y, x ≤ a i → y ≤ b i → size (F i x y) ≤ d i)
    (step : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f →
      ∀ (x y : J → ℕ) (u v : J → Bool), Can t x → Can t y → Can t u → Can t v →
      Can t (fun j => F (f j) (x j) (y j)) →
      Can t (fun j => F (f j) (Nat.bit (u j) (x j)) (Nat.bit (v j) (y j)))) :
    Can s (fun i => F i (a i) (b i)) := by
  let N := fun i => (a i).size + (b i).size
  have clock : Can s (fun i => mark (N i)) :=
    (h.binary.append k.binary).tally.congr (fun _ => by simp [N,Nat.size_eq_bits_len])
  let S := fun i j => F i (part (a i) (N i-j)) (part (b i) (N i-j))
  have start : Can s (fun i => S i 0) := by
    apply init.congr
    intro i
    unfold S
    rw [Nat.sub_zero,part_over (Nat.le_add_right ..),part_over (Nat.le_add_left ..)]
  apply Can.congr (x:=fun i => S i (N i)) _ (fun i => by simp [S])
  apply clock.times S start c (fun i j _ => bound i _ _ (part_le ..) (part_le ..))
  intro J t f r l le num prev
  have past := (clock.pull r).subCount num
  have next := (clock.pull r).subCount num.countSucc
  have hi := h.pull r
  have lo := k.pull r
  apply (step r _ _ _ _ (hi.shifted past) (lo.shifted past) (hi.shifted next).low
    (lo.shifted next).low prev).congr
  intro j
  rw [part_line (le j),part_line (le j)]

theorem byBits (h : Can s a) (F : I → ℕ → α) (init : Can s (fun i => F i 0))
    (c : Small s.base d) (bound : ∀ i x, x ≤ a i → size (F i x) ≤ d i)
    (step : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f →
      ∀ (x : J → ℕ) (u : J → Bool), Can t x → Can t u →
      Can t (fun j => F (f j) (x j)) →
      Can t (fun j => F (f j) (Nat.bit (u j) (x j)))) :
    Can s (fun i => F i (a i)) := by
  apply h.bigEndian (fixed _ 0) (fun i x _ => F i x) init c
    (fun i x _ hx _ => bound i x hx)
  intro J t f r x y u v hx _ hu _ prev
  exact step r x u hx hu prev

end Can
end Lemmata.PerfectComm.StabGen.Binary
