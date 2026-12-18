module

public import Lemmata.PerfectComm.Deterministic.Binary.Lists

@[expose] public section

/-! Indexed iteration on a unary tally. This is derived from fold.
A binary-coded magnitude will be used as a loop count only after
proving that its value, rather than just its bit length, is small. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

def mark (n : ℕ) := List.replicate n ()

@[simp] theorem mark_length (n : ℕ) : (mark n).length = n := by simp [mark]

theorem mark_succ (n : ℕ) : mark (n+1) = () :: mark n := List.replicate_succ

theorem size_mark (n : ℕ) : size (mark n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mark_succ,size_cons,ih,show size () = 1 from rfl]
    omega

omit [Wire α] in
theorem map_unit (L : List α) : L.map (fun _ => ()) = mark L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.map_cons,List.length_cons,mark_succ,ih]

namespace Can

theorem tally (h : Can s L) : Can s (fun i => mark (L i).length) :=
  (h.map (fun _ _ => ()) (by intros; exact fixed _ _)).congr (fun _ => map_unit _)

theorem count (h : Can s (fun i => mark (a i))) : Small s.base a :=
  h.length.mono (fun _ => (mark_length _).ge)

theorem countSucc (h : Can s (fun i => mark (a i))) :
    Can s (fun i => mark (a i + 1)) :=
  ((fixed _ ()).cons h).congr (fun _ => (mark_succ _).symm)

theorem times (h : Can s (fun i => mark (a i))) (S : I → ℕ → α)
    (init : Can s (fun i => S i 0)) (k : Small s.base b)
    (bound : ∀ i j, j ≤ a i → size (S i j) ≤ b i)
    (body : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f →
      ∀ (l : J → ℕ), (∀ j, l j < a (f j)) →
      Can t (fun j => mark (l j)) → Can t (fun j => S (f j) (l j)) →
      Can t (fun j => S (f j) (l j+1))) :
    Can s (fun i => S i (a i)) := by
  let F : I → List Unit × α → List Unit × α :=
    fun i x => (mark (x.1.length+1),S i (x.1.length+1))
  let z := fun i => (mark 0,S i 0)
  have eq (i : I) (j : ℕ) : (F i)^[j] (z i) = (mark j,S i j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [F,mark_length]
  have small := (((Small.const s.base 2).mul h.count).add (Small.const _ 1)).add k
  suffices hh : Can s (fun i => (F i)^[(mark (a i)).length] (z i)) by
    exact hh.snd.congr (fun i => by simp [eq])
  apply h.iterate ((fixed _ (mark 0)).pair init) F (small.add (Small.const _ 1))
  · intro i j le
    rw [mark_length] at le
    rw [eq,size_pair,size_mark]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _) (bound i j le)) _
  · intro J t f r l le prev
    simp only [mark_length] at le
    change Can t (fun j => (F (f j))^[l j] (z (f j))) at prev
    change Can t (fun j => F (f j) ((F (f j))^[l j] (z (f j))))
    simp only [eq] at prev ⊢
    simp only [F,mark_length]
    exact prev.fst.countSucc.pair (body r l le prev.fst prev.snd)

theorem drop (h : Can s L) (n : Can s (fun i => mark (a i))) :
    Can s (fun i => (L i).drop (a i)) := by
  apply n.times (fun i j => (L i).drop j) (h.congr (fun _ => by simp)) h.bound
  · intro i j _
    exact size_suffix (List.drop_suffix ..)
  · intro J t f r l le _ prev
    exact prev.tail.congr (fun _ => List.tail_drop)

theorem take (h : Can s L) (n : Can s (fun i => mark (a i))) :
    Can s (fun i => (L i).take (a i)) := by
  let S := fun i j => (L i).take j
  apply n.times S (fixed _ []) h.bound
  · intro i j _
    have b := size_append ((L i).take j) ((L i).drop j)
    rw [List.take_append_drop] at b
    have c : 1 ≤ size ((L i).drop j) := by cases (L i).drop j <;> simp
    unfold S
    omega
  · intro J t f r l le num prev
    have tail := (h.pull r).drop num
    apply tail.isNil.branch
    · intro K w u d e
      apply (prev.pull d).congr
      intro j
      have z := List.drop_eq_nil_iff.mp (e j)
      unfold S
      rw [List.take_of_length_le z,List.take_of_length_le (z.trans (Nat.le_succ _))]
    · intro K w u d e
      let x := fun j => ((L (f (u j))).drop (l (u j))).head (e j)
      have hd : Can w x := ((tail.pull d).uncons (x:=x)
        (M:=fun j => ((L (f (u j))).drop (l (u j))).tail)
        (fun _ => (List.cons_head_tail _).symm)).1
      apply ((prev.pull d).append hd.single).congr
      intro j
      have lt : l (u j) < (L (f (u j))).length :=
        lt_of_not_ge (fun ge => e j (List.drop_eq_nil_iff.mpr ge))
      unfold S
      rw [List.take_succ_eq_append_getElem lt]
      simp [x,List.head_drop]

theorem tabulate (h : Can s (fun i => mark (a i))) (F : I → ℕ → β)
    (k : Small s.base b)
    (bound : ∀ i j, j < a i → size (F i j) ≤ b i)
    (body : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f →
      ∀ (l : J → ℕ), (∀ j, l j < a (f j)) →
      Can t (fun j => mark (l j)) → Can t (fun j => F (f j) (l j))) :
    Can s (fun i => (List.range (a i)).map (F i)) := by
  apply h.times (fun i j => (List.range j).map (F i)) (fixed _ [])
    ((Small.const _ 1).add (h.count.mul (k.add (Small.const _ 1))))
  · intro i j le
    have sm : ∀ v ∈ (List.range j).map (F i), size v ≤ b i := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact bound i x ((List.mem_range.mp hx).trans_le le)
    exact (size_list sm).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by simpa using le)) _)
  · intro J t f r l le num prev
    exact (prev.append (body r l le num).single).congr (fun _ => by simp [List.range_succ])

end Can
end Lemmata.PerfectComm.StabGen.Binary
