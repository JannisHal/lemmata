module

public import Lemmata.PerfectComm.Separator.Perfect
public import Lemmata.PerfectComm.Separator.Components

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V : Type} {G : SimpleGraph V} {W : Set V} {a b : V} {n : ℕ} {f : ℕ → V}

/-- A walk from a to b with all internal vertices in W. -/
structure Inside (G : SimpleGraph V) (W : Set V) (a b : V) (n : ℕ) (f : ℕ → V) : Prop where
  head : f 0 = a
  tail : f n = b
  mid : ∀ i, 0 < i → i < n → f i ∈ W
  next : ∀ i, i < n → G.Adj (f i) (f (i+1))

def Chordless (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop :=
  ∀ i j, i < j → j ≤ n →
    f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ j = i+1)

lemma Inside.add {c : V} (h : Inside G W a b n f) (bw : b ∈ W) (edge : G.Adj b c) :
    ∃ g, Inside G W a c (n+1) g := by
  let g (i : ℕ) := if i ≤ n then f i else c
  refine ⟨g,by simp [g,h.head],by simp [g],?_,?_⟩
  · intro i hi lo
    rw [show g i = f i by simp [g,show i ≤ n by omega]]
    by_cases eq : i = n
    · simpa only [eq,h.tail] using (show f n ∈ W from h.tail.symm ▸ bw)
    exact h.mid i hi (by omega)
  · intro i hi
    by_cases eq : i = n
    · subst i; simpa [g,h.tail]
    simp only [g,ite_eq_left (show i ≤ n by omega),ite_eq_left (show i+1 ≤ n by omega)]
    exact h.next i (by omega)

lemma AntiConn.walk (hw : AntiConn G W) (left : ∃ x ∈ W, Gᶜ.Adj a x)
    (right : ∃ x ∈ W, Gᶜ.Adj b x) : ∃ n f, Inside Gᶜ W a b n f := by
  let X := {x ∈ W | ∃ n f, Inside Gᶜ W a x n f}
  have eq : X = W := by
    obtain ⟨x,hx,ax⟩ := left
    have ne : X.Nonempty := by
      refine ⟨x,hx,1,(fun t => if t=0 then a else x),rfl,rfl,?_,?_⟩
      · intro t h1 h2; omega
      · intro t ht; obtain rfl : t = 0 := by omega
        exact ax
    by_contra no
    obtain ⟨y,⟨hy,n,f,hf⟩,z,hz,nz,yz⟩ := hw.2 X (fun _ h => h.1) ne no
    have diff : y ≠ z := by rintro rfl; exact nz ⟨hy,n,f,hf⟩
    exact nz ⟨hz,n+1,hf.add hy ⟨diff,yz⟩⟩
  obtain ⟨x,hx,bx⟩ := right
  obtain ⟨_,n,f,hf⟩ := (show x ∈ X by rwa [eq])
  exact ⟨n+1,hf.add hx bx.symm⟩

lemma Inside.shorten (h : Inside G W a b n f) {i j : ℕ} (gap : i+1 < j)
    (hi : j ≤ n) (edge : G.Adj (f i) (f j)) :
    ∃ m < n, ∃ g, Inside G W a b m g := by
  let d := j-(i+1)
  have pd : 0 < d := by unfold d; omega
  have eq : i+1+d = j := by unfold d; omega
  let g (t : ℕ) := if t ≤ i then f t else f (t+d)
  refine ⟨n-d,by omega,g,by simp [g,h.head],?_,?_,?_⟩
  · simp [g,not_le.mpr (show i < n-d by omega),Nat.sub_add_cancel (show d ≤ n by omega),h.tail]
  · intro t pos ht
    unfold g
    split <;> apply h.mid <;> omega
  · intro t ht
    rcases lt_trichotomy t i with e|e|e
    · rw [show g t = f t by simp [g,e.le],show g (t+1) = f (t+1) by simp [g,e]]
      exact h.next t (by omega)
    · subst t
      simpa [g,eq]
    · have h1 : i < t+1 := by omega
      simp only [g,ite_eq_right (not_le.mpr e),ite_eq_right (not_le.mpr h1)]
      rw [show t+1+d=t+d+1 by omega]
      exact h.next (t+d) (by omega)

lemma AntiConn.shortest (hw : AntiConn G W) (left : ∃ x ∈ W, Gᶜ.Adj a x)
    (right : ∃ x ∈ W, Gᶜ.Adj b x) (ab : G.Adj a b) (bw : b ∉ W) :
    ∃ n f, 2 ≤ n ∧ Inside Gᶜ W a b n f ∧ Chordless Gᶜ n f := by
  have ex := hw.walk left right
  let n := Nat.find ex
  obtain ⟨f,h⟩ := Nat.find_spec ex
  have h : Inside Gᶜ W a b n f := h
  have len : 2 ≤ n := by
    by_contra! no
    rcases (show n = 0 ∨ n = 1 by omega) with e|e
    · exact ab.ne (h.head.symm.trans (e ▸ h.tail))
    · have edge := h.next 0 (by omega)
      rw [h.head,show 0+1 = n by omega,h.tail] at edge
      exact edge.2 ab
  have step (i j : ℕ) (ij : i < j) (jn : j ≤ n) :
      Gᶜ.Adj (f i) (f j) ↔ j=i+1 := by
    refine ⟨fun edge => by_contra fun neq => ?_,fun eq => eq.symm ▸ h.next i (by omega)⟩
    obtain ⟨m,lt,walk⟩ := h.shorten (i:=i) (by omega) jn edge
    exact lt.not_ge (Nat.find_min' ex walk)
  refine ⟨n,f,len,h,?_⟩
  intro i j ij jn
  refine ⟨?_,step i j ij jn⟩
  intro equal
  by_cases e : j = n
  · subst j
    have fi := equal.trans h.tail
    by_cases i0 : i=0
    · subst i; exact ab.ne (h.head.symm.trans fi)
    exact bw (fi ▸ h.mid i (by omega) ij)
  · have edge : Gᶜ.Adj (f i) (f (j+1)) := by rw [equal]; exact h.next j (by omega)
    have := (step i (j+1) (by omega) (by omega)).mp edge
    omega

end Lemmata.PerfectComm.Separator
