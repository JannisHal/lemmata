module

public import Lemmata.TspBounds.Intervals.Plan

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A minimum score with minimum secondary cost gives a legal pair of
strings on every list. The argument changes one list at a time. -/

namespace Intervals.Lines
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.Paired

variable {J U X : Type} [DecidableEq U] {l : ℕ}
    {P : Plan J (Switch U l) X} (L : Lines P)

def change (w : Switch U l → Bool) (v : Color × U) (i j : ℕ) (e : Switch U l) :=
  if e.1 = v then flipAt i j (line w v) e.2 else w e

lemma line_same (w : Switch U l → Bool) (v : Color × U) (i j : ℕ) :
    line (change w v i j) v = flipAt i j (line w v) := by
  funext k
  simp [line, change]

lemma line_other (w : Switch U l → Bool) (v : Color × U) (i j : ℕ)
    (u : Color × U) (h : u ≠ v) : line (change w v i j) u = line w u := by
  funext k
  simp [line, change, h]

lemma read_at (c : Color) (u : U) (k : Fin l) (s : Bool) :
    P.atRow (L.column c (u,k,s)) c = (((c,u),k),s) := by
  have hh := P.at_row (((c,u),k),s)
  rw [L.colors] at hh
  exact hh

variable [Fintype J] [DecidableEq J]

lemma flag_change (b : J → Bool) (w : Switch U l → Bool) (c : Color)
    (v : U) (i j : ℕ) (u : U) (k : Fin l) (s : Bool) :
    flags P b (change w (c,v) i j) (L.column c (u,k,s)) =
      if u = v ∧ i ≤ k.val ∧ k.val < j then !(flags P b w (L.column c (u,k,s)))
      else flags P b w (L.column c (u,k,s)) := by
  let r := L.column c (u,k,s)
  let y := fun d => w (P.atRow r d).1
  have ho (d : Color) (hd : d ≠ c) :
      change w (c,v) i j (P.atRow r d).1 = y d := by
    have hc := P.color_at r d
    rw [L.colors] at hc
    exact ite_eq_right (fun h => hd (hc.symm.trans (congrArg Prod.fst h)))
  simp only [flags_at]
  by_cases h : u = v ∧ i ≤ k.val ∧ k.val < j
  · have he : (fun d => change w (c,v) i j (P.atRow r d).1) = Fourth.flip c y := by
      funext d
      by_cases hd : d = c
      · subst d
        simp [y, r, L.read_at, Fourth.flip, change, flipAt, line, h.1, h.2]
      · simp [Fourth.flip, hd, ho d hd]
    rw [ite_eq_left h]
    change (b r ^^ parity univ (fun d => change w (c,v) i j (P.atRow r d).1)) =
      !(b r ^^ parity univ y)
    rw [he, parity_flip, ite_eq_left (mem_univ c)]
    cases b r <;> cases parity univ y <;> decide
  · have he : (fun d => change w (c,v) i j (P.atRow r d).1) = y := by
      funext d
      by_cases hd : d = c
      · subst d
        by_cases huv : u = v
        · simp [r, y, L.read_at, change, flipAt, line, huv, show ¬(i ≤ k.val ∧ k.val < j)
            from fun h' => h ⟨huv,h'⟩]
        · simp [r, y, L.read_at, change, huv]
      · exact ho d hd
    rw [ite_eq_right h]
    exact congrArg (fun z => b r ^^ parity univ z) he

lemma read_change (b : J → Bool) (w : Switch U l → Bool) (c : Color)
    (v : U) (i j : ℕ) (u : U) (k : Fin l) :
    L.readings c (flags P b (change w (c,v) i j)) u k =
      if u = v ∧ i ≤ k.val ∧ k.val < j then flipPair (L.readings c (flags P b w) u k)
      else L.readings c (flags P b w) u k := by
  change (flags P b _ (L.column c (u,k,false)), flags P b _ (L.column c (u,k,true))) = _
  rw [L.flag_change, L.flag_change]
  split <;> rfl

lemma outside {V : Type} [Fintype V] [DecidableEq V] (f g : V → ℕ) (v : V)
    (h : ∀ u, u ≠ v → f u = g u) : (∑ u, f u) + g v = (∑ u, g u) + f v := by
  have hr := sum_congr (s₁ := univ.erase v) rfl (fun u hu => h u (mem_erase.mp hu).1)
  rw [← add_sum_erase _ f (mem_univ v), ← add_sum_erase _ g (mem_univ v), hr]
  exact add_right_comm _ _ _ |>.trans (by rw [add_comm (f v) (g v), add_right_comm])

variable [Fintype U]

lemma change_flags (b : J → Bool) (w : Switch U l → Bool) (c : Color)
    (v : U) (i j : ℕ) :
    (P.G.flags b (change w (c,v) i j)).card +
      2*flagsIn (L.readings c (flags P b w) v) i j ≤
        (P.G.flags b w).card + 2*(j-i) := by
  let x := L.readings c (flags P b w)
  let y := L.readings c (flags P b (change w (c,v) i j))
  have hs : ∀ u, u ≠ v → y u = x u := by
    intro u hu
    funext k
    simp [y,x,L.read_change,hu]
  have ht := outside (fun u => paired (y u)) (fun u => paired (x u)) v
    (fun u hu => congrArg paired (hs u hu))
  have ha := flags_flip (i := i) (j := j) (x v) (y v) (fun k => by
    simp [y,x,L.read_change])
  rw [L.flags_card _ _ c, L.flags_card _ w c]
  change (∑ u, paired (y u)) + 2*flagsIn (x v) i j ≤ (∑ u, paired (x u)) + 2*(j-i)
  omega

def priority (w : Switch U l → Bool) := ∑ v, early (breaks (line w v))

omit [Fintype J] [DecidableEq J] in
include L in
lemma change_links (w : Switch U l → Bool) (v : Color × U) {i j : ℕ} (hij : i < j) :
    (P.O.marks (change w v i j)).card + 2*mark (breaks (line w v)) i +
      2*mark (breaks (line w v)) j ≤ (P.O.marks w).card + 2 := by
  have ht := outside (fun u => count (breaks (line (change w v i j) u)))
    (fun u => count (breaks (line w u))) v (fun u hu => by rw [line_other w v i j u hu])
  rw [line_same] at ht
  have hb := two_links (line w v) hij
  rw [L.marks_card, L.marks_card w]
  omega

omit [Fintype J] [DecidableEq J] in
lemma improve (w : Switch U l → Bool) (v : Color × U) {i j : ℕ} (hij : i < j)
    (hj : j ≤ l) (hi : mark (breaks (line w v)) i = 1) :
    priority (change w v i j) < priority w := by
  have ht := outside (fun u => early (breaks (line (change w v i j) u)))
    (fun u => early (breaks (line w u))) v (fun u hu => by rw [line_other w v i j u hu])
  rw [line_same] at ht
  have hb := earlier_gain (line w v) hij hj hi
  unfold priority
  omega

def Best (P : Plan J (Switch U l) X) (b : J → Bool) (w : Switch U l → Bool) :=
  ∀ v, P.G.score P.O b w ≤ P.G.score P.O b v ∧
    (P.G.score P.O b w = P.G.score P.O b v → priority w ≤ priority v)

omit [DecidableEq J] in
lemma best (P : Plan J (Switch U l) X) (b : J → Bool) : ∃ w, Best P b w := by
  obtain ⟨w, hw⟩ := prioritize (P.G.score P.O b) priority (fun _ => 0)
  exact ⟨w, fun v => ⟨(hw v).1, fun h => ((hw v).2 h).1⟩⟩

theorem legal {b : J → Bool} {w : Switch U l → Bool} (h : Best P b w)
    (c : Color) (v : U) :
    Legal (L.readings c (flags P b w) v) (breaks (line w (c,v))) := by
  intro i j hij hj
  have hf := L.change_flags b w c v i j
  have hm := L.change_links w (c,v) hij
  obtain ⟨hs, he⟩ := h (change w (c,v) i j)
  unfold Cubic.score at hs he
  by_cases hi : mark (breaks (line w (c,v))) i = 0
  · omega
  · have hb : mark (breaks (line w (c,v))) i = 1 := by
      unfold mark at *
      split at hi
      next hlt =>
        rw [dite_eq_left hlt]
        cases hh : breaks _ _ <;> simp [hh] at *
      · contradiction
    have := improve w (c,v) hij hj hb
    omega

end Intervals.Lines
