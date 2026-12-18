module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Strip

/-! Before inserting tests, traverse every variable strip in the direction of its
assigned bit. Concatenate those strips and the individual docks in any cyclic order. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

namespace LPPCP.TSP.Layout
variable {V I C : Type} (L : Layout V I C) (y : V → Bool) (T : Tour (V ⊕ C))

def entry : V ⊕ C → Base V I C
  | .inl v => base v (.cap (y v))
  | .inr c => .inr c

def last : V ⊕ C → Base V I C
  | .inl v => base v (.cap (!y v))
  | .inr c => .inr c

def walk : Base V I C → Base V I C
  | .inl (v,.cap s) => if s = y v then base v (.guard (L.start s) s) else entry y (T.val (.inl v))
  | .inl (v,.guard i s) => if s = y v then base v (.port i s) else base v (L.mate i s)
  | .inl (v,.port i s) => if s = y v then base v (.port i (!s)) else base v (.guard i s)
  | .inr c => entry y (T.val (.inr c))

@[simp] lemma walk_last (x : V ⊕ C) : L.walk y T (last y x) = entry y (T.val x) := by
  cases x <;> simp [walk,last,base]

lemma walk_surj : Function.Surjective (L.walk y T) := by
  have he (x : V ⊕ C) : ∃ a, L.walk y T a = entry y x := by
    obtain ⟨z,rfl⟩ := T.val.surjective x
    exact ⟨_,L.walk_last y T z⟩
  rintro (⟨v,j⟩|c)
  · cases j with
    | cap s =>
      by_cases h : s = y v
      · subst s; exact he (.inl v)
      · exact ⟨base v (.guard (L.start s) s),by simp [base,walk,h]⟩
    | guard i s =>
      by_cases h : s = y v
      · by_cases hi : i = L.start s
        · exact ⟨base v (.cap s),by simp [base,walk,h,hi]⟩
        · have hm := (L.mate_next (s := !s) (i := i) (by simpa using hi)).2
          rw [h] at hm
          exact ⟨base v (.guard (L.step (!s) i) (!s)),by simp [base,walk,hm,h]⟩
      · exact ⟨base v (.port i s),by simp [base,walk,h]⟩
    | port i s =>
      by_cases h : s = y v
      · exact ⟨base v (.guard i s),by simp [base,walk,h]⟩
      · have heq : (!s) = y v := by cases s <;> cases hv : y v <;> simp_all
        exact ⟨base v (.port i (!s)),by rw [walk,ite_eq_left heq,Bool.not_not]⟩
  · exact he (.inr c)

/-- Invariance under the successor is constant along each entire strip. -/
lemma strip_constant [Fintype I] (p : Base V I C → Prop)
    (hp : ∀ a, p a ↔ p (L.walk y T a)) (v : V) (j : Site I) :
    p (entry y (.inl v)) ↔ p (base v j) := by
  let d := y v
  have h₀ : p (entry y (.inl v)) ↔ p (base v (.guard (L.start d) d)) := by
    simpa [entry,walk,base,d] using hp (base v (.cap d))
  have h₁ (i) : p (base v (.guard i d)) ↔ p (base v (.port i d)) := by
    simpa [walk,base,d] using hp (base v (.guard i d))
  have h₂ (i) : p (base v (.port i d)) ↔ p (base v (.port i (!d))) := by
    simpa [walk,base,d] using hp (base v (.port i d))
  have h₃ (i) : p (base v (.port i (!d))) ↔ p (base v (.guard i (!d))) := by
    simpa [walk,base,d] using hp (base v (.port i (!d)))
  have h₄ (i) : p (base v (.guard i (!d))) ↔ p (base v (L.mate i (!d))) := by
    simpa [walk,base,d] using hp (base v (.guard i (!d)))
  have h (i) : p (entry y (.inl v)) ↔ p (base v (.guard i d)) := by
    let U : Tour I := ⟨L.step d,by unfold step; split; exact L.order.property.inv; exact L.order.property⟩
    apply U.all (fun a => p (entry y (.inl v)) ↔ p (base v (.guard a d))) _ (L.start d) i h₀
    intro a ha
    by_cases hlast : a = L.start (!d)
    · subst a; change _ ↔ p (base v (.guard (L.step d (L.start (!d))) d)); rwa [L.step_start]
    · have h' := (ha.trans (h₁ a)).trans ((h₂ a).trans ((h₃ a).trans (h₄ a)))
      rw [(L.mate_next hlast).1] at h'; exact h'
  have hg (i) : p (entry y (.inl v)) ↔ p (base v (.guard i (!d))) :=
    (h i).trans ((h₁ i).trans ((h₂ i).trans (h₃ i)))
  have hs (s : Bool) : s = d ∨ s = !d := by cases s <;> cases d <;> simp
  cases j with
  | cap s =>
    rcases hs s with rfl|rfl
    · rfl
    · have he := (hg (L.start (!d))).trans (h₄ (L.start (!d)))
      rwa [mate_start] at he
  | guard i s => rcases hs s with rfl|rfl; exact h i; exact hg i
  | port i s => rcases hs s with rfl|rfl; exact (h i).trans (h₁ i); exact (hg i).trans (h₃ i).symm

def backbone [Fintype V] [Fintype I] [Fintype C] : Tour (Base V I C) :=
  Tour.ofNext (L.walk y T) (L.walk_surj y T) (by
    intro p hp a b
    have he (x) : p (entry y x) ↔ p (last y x) := by
      cases x with
      | inl v => exact L.strip_constant y T p hp v _
      | inr c => rfl
    have ht (x) : p (entry y x) ↔ p (entry y (T.val x)) := by
      rw [he x,hp (last y x),walk_last]
    have h (z : Base V I C) : ∃ x, p (entry y x) ↔ p z := by
      rcases z with ⟨v,j⟩|c
      · exact ⟨_,L.strip_constant y T p hp v j⟩
      · exact ⟨.inr c,Iff.rfl⟩
    obtain ⟨x,hx⟩ := h a; obtain ⟨z,hz⟩ := h b
    exact hx.symm.trans ((T.same (fun r => p (entry y r)) ht x z).trans hz))

lemma walk_ok (free : C → Prop) (z : Base V I C) : L.allowed free (.inl z) (.inl (L.walk y T z)) := by
  have hentry (x : V ⊕ C) (a : Node V I C) : L.ok free false (.inl (entry y x)) a := by
    cases x <;> trivial
  rcases z with ⟨v,j⟩|c
  · cases j with
    | cap s =>
      rw [walk]; split
      · exact ⟨trivial,.inr (by rw [mate_start])⟩
      · exact ⟨trivial,hentry _ _⟩
    | guard i s =>
      rw [walk]; split
      · exact ⟨.inl rfl,.inl rfl⟩
      · refine ⟨.inr rfl,?_⟩
        by_cases hi : i = L.start s
        · rw [hi,mate_start]; trivial
        · obtain ⟨h₁,h₂⟩ := L.mate_next (i := i) (s := !s) (by simpa using hi)
          rw [Bool.not_not] at h₁ h₂
          rw [h₁]; exact .inr (by rw [h₂])
    | port i s =>
      rw [walk]; split
      · exact ⟨.inr (.inl rfl),.inr (.inl (by rw [Bool.not_not]))⟩
      · exact ⟨.inl rfl,.inl rfl⟩
  · exact ⟨trivial,hentry _ _⟩
end LPPCP.TSP.Layout
