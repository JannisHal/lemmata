module

public import Lemmata.PerfectComm.Deterministic.Binary.Fold

@[expose] public section

/-! List transformations, including iteration with a data-dependent
number of steps. Every copy and structural test is charged. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

theorem size_append (l m : List α) : size (l ++ m) + 1 = size l + size m := by
  induction l with
  | nil => simp [Nat.add_comm]
  | cons h t ih => rw [List.cons_append,size_cons,size_cons]; omega

theorem size_suffix {l m : List α} (e : l <:+ m) : size l ≤ size m := by
  obtain ⟨t,rfl⟩ := e
  have aux : ∀ L : List α, 1 ≤ size L := by
    intro L
    cases L <;> simp
  have := size_append t l
  have := aux t
  omega

@[simp] theorem size_reverse (l : List α) : size l.reverse = size l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.reverse_cons,size_cons]
    have := size_append t.reverse [h]
    rw [size_cons,size_nil] at this
    omega

omit [Wire α] [Wire β] in
theorem fold_const (L : List α) (F : β → β) (z : β) :
    L.foldr (fun _ x => F x) z = F^[L.length] z := by
  induction L with
  | nil => rfl
  | cons h l ih => rw [List.foldr_cons,List.length_cons,ih,Function.iterate_succ_apply']

namespace Can

theorem length (h : Can s L) : Small s.base (fun i => (L i).length) :=
  h.bound.mono fun _ => length_le_size _

theorem iterate (h : Can s L) (init : Can s u) (F : I → β → β)
    (k : Small s.base a)
    (bound : ∀ i j, j ≤ (L i).length → size ((F i)^[j] (u i)) ≤ a i)
    (body : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f →
      ∀ (l : J → ℕ), (∀ j, l j < (L (f j)).length) →
      Can t (fun j => (F (f j))^[l j] (u (f j))) →
      Can t (fun j => F (f j) ((F (f j))^[l j] (u (f j))))) :
    Can s (fun i => (F i)^[(L i).length] (u i)) := by
  apply Can.congr _ (fun i => fold_const (L i) (F i) (u i))
  apply h.foldr init (fun i _ x => F i x) k
  · intro i l m
    rw [fold_const]
    exact bound i _ m.length_le
  · intro J t f r y l mem _ prev
    simp only [fold_const] at prev ⊢
    exact body r _ (fun _ => (mem _).length_le) prev

theorem append (h : Can s L) (k : Can s M) :
    Can s (fun i => L i ++ M i) := by
  have eq (l m : List α) : l.foldr List.cons m = l ++ m := by
    induction l <;> simp_all only [List.foldr_cons,List.cons_append,List.foldr_nil,List.nil_append]
  apply Can.congr _ (fun i => eq (L i) (M i))
  apply h.foldr k (fun _ => List.cons) (h.bound.add k.bound)
  · intro i l m
    rw [eq]
    have := size_append l (M i)
    have := size_suffix m
    omega
  · intro J t f r x l _ a b
    exact a.cons b

theorem single (h : Can s x) : Can s (fun i => [x i]) := h.cons (nil _ _)

theorem reverse (h : Can s L) : Can s (fun i => (L i).reverse) := by
  let F : α → List α → List α := fun x l => l ++ [x]
  have eq (l : List α) : l.foldr F [] = l.reverse := by
    induction l with
    | nil => rfl
    | cons h t ih => rw [List.foldr_cons,ih,List.reverse_cons]
  apply Can.congr _ (fun i => eq (L i))
  apply h.foldr (nil _ α) (fun _ => F) h.bound
  · intro i l m
    rw [eq,size_reverse]
    exact size_suffix m
  · intro J t f r x l _ a b
    exact b.append a.single

theorem map (h : Can s L) (F : I → α → β)
    (body : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f →
      ∀ (x : J → α), Can t x → (∀ j, x j ∈ L (f j)) →
      Can t (fun j => F (f j) (x j))) :
    Can s (fun i => (L i).map (F i)) := by
  let J := (i : I) × {x // x ∈ L i}
  let f : J → I := fun j => j.1
  let arg : J → α := fun j => j.2.val
  have z : Small (via s f) (fun j => size (arg j)) :=
    (h.bound.reindex (t:=via s f) (f:=f) (fun _ => rfl)).mono (fun j => size_mem j.2.property)
  obtain ⟨r,k⟩ := extended (z:=arg) z
  obtain ⟨c,hc⟩ := (body r arg k (fun j => j.2.property)).bound
  apply Can.congr _ (fun i => (List.map_eq_foldr (f:=F i) (l:=L i)).symm)
  apply h.foldr (nil _ β) (fun i x l => F i x :: l)
    ((Small.const _ 1).add (h.length.mul ((Small.budget s.base c).add (Small.const _ 1))))
  · intro i l m
    rw [← List.map_eq_foldr]
    have sm : ∀ v ∈ l.map (F i), size v ≤ budget s.base c i := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact hc ⟨i,x,m.subset hx⟩
    exact (size_list sm).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by simpa using m.length_le)) _)
  · intro K w u d x l m a b
    exact (body d x a (fun j => (m j).subset (List.mem_cons_self ..))).cons b

end Can
end Lemmata.PerfectComm.StabGen.Binary
