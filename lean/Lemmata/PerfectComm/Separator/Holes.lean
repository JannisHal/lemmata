module

public import Lemmata.PerfectComm.Separator.Paths
public import Mathlib.Tactic.IntervalCases

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V : Type} {G : SimpleGraph V} {n : ℕ} {f : ℕ → V}

def appendV (f : ℕ → V) (n : ℕ) (x : V) (i : ℕ) := if i ≤ n then f i else x

lemma Chordless.more (c : Chordless G n f) (x : V)
    (tail : ∀ i, i ≤ n → f i ≠ x ∧ (G.Adj (f i) x ↔ i = n)) :
    Chordless G (n+1) (appendV f n x) := by
  intro i j ij jn
  rw [appendV,ite_eq_left (show i ≤ n by omega),appendV]
  by_cases e : j ≤ n
  · rw [ite_eq_left e]; exact c i j ij e
  · rw [ite_eq_right e]
    obtain ⟨ne,ad⟩ := tail i (by omega)
    exact ⟨ne,ad.trans (by omega)⟩

lemma Chordless.close (c : Chordless G n f) (x : V)
    (tail : ∀ i, i ≤ n → f i ≠ x ∧ (G.Adj (f i) x ↔ i = 0 ∨ i = n)) :
    Cyclic G (n+2) (appendV f n x) := by
  intro i j ij jn
  rw [appendV,ite_eq_left (show i ≤ n by omega),appendV]
  by_cases e : j ≤ n
  · rw [ite_eq_left e]
    obtain ⟨ne,ad⟩ := c i j ij e
    exact ⟨ne,ad.trans (by omega)⟩
  · rw [ite_eq_right e]
    obtain ⟨ne,ad⟩ := tail i (by omega)
    exact ⟨ne,ad.trans (by omega)⟩

lemma OddHoleFree.parity (hf : OddHoleFree Gᶜ) : Parity G := by
  intro W Q P ac qw st out cp a ha b hb x hx y hy z hz ax bx ay by' az bz
  have ab : G.Adj a b := cp ha hb (by rintro rfl; contradiction)
  have miss (p : V) (hp : p ∈ P) (r : V) (hr : r ∈ Q) (no : ¬G.Adj p r) :
      p ∉ W ∧ ∃ x ∈ W, Gᶜ.Adj p x := by
    have nw : p ∉ W := fun hw => no (qw hr p hw)
    have h := out hp
    change ¬∀ w ∈ W, G.Adj w p at h
    push Not at h
    obtain ⟨w,hw,wp⟩ := h
    exact ⟨nw,w,hw,fun e => nw (e.symm ▸ hw),asymm_not wp⟩
  obtain ⟨_,left⟩ := miss a ha y hy ay
  obtain ⟨bn,right⟩ := miss b hb x hx bx
  obtain ⟨n,f,len,h,c⟩ := ac.shortest left right ab bn
  have dis (r : V) (hr : r ∈ Q) (i) (hi : i ≤ n) : f i ≠ r := by
    by_cases zero : i=0
    · subst i; rw [h.head]; exact fun e => out ha (e.symm ▸ qw hr)
    by_cases last : i=n
    · subst i; rw [h.tail]; exact fun e => out hb (e.symm ▸ qw hr)
    exact (qw hr _ (h.mid i (by omega) (by omega))).ne
  have mid (r : V) (hr : r ∈ Q) (i : ℕ) (pos : 0 < i) (lo : i < n) :
      ¬Gᶜ.Adj (f i) r := fun e => e.2 (qw hr _ (h.mid i pos lo))
  rcases Nat.mod_two_eq_zero_or_one n with ev|odd
  · have path : Chordless Gᶜ (n+1) (appendV f n x) := by
      apply c.more
      intro i hi
      refine ⟨dis x hx i hi,?_⟩
      by_cases last : i = n
      · subst i; exact iff_of_true ⟨dis x hx n le_rfl,by rw [h.tail]; exact bx⟩ rfl
      refine iff_of_false ?_ last
      by_cases zero : i=0
      · subst i; rw [h.head]; exact fun e => e.2 ax
      exact mid x hx i (by omega) (by omega)
    refine hf (n+1+2) _ (by omega) (by omega) (path.close y ?_)
    intro i hi
    by_cases last : i=n+1
    · subst i
      have ne : x ≠ y := by rintro rfl; contradiction
      rw [appendV,ite_eq_right (show ¬ n+1 ≤ n by omega)]
      exact ⟨ne,iff_of_true ⟨ne,st hx hy⟩ (.inr rfl)⟩
    have ii : i ≤ n := by omega
    rw [appendV,ite_eq_left ii]
    refine ⟨dis y hy i ii,?_⟩
    by_cases zero : i=0
    · subst i; exact iff_of_true ⟨dis y hy _ ii,by rw [h.head]; exact ay⟩ (.inl rfl)
    refine iff_of_false ?_ (by omega)
    by_cases e : i=n
    · subst i; rw [h.tail]; exact fun a => a.2 by'
    exact mid y hy i (by omega) (by omega)
  · refine hf (n+2) _ (by omega) (by omega) (c.close z ?_)
    intro i hi
    refine ⟨dis z hz i hi,?_⟩
    by_cases zero : i=0
    · subst i; exact iff_of_true ⟨dis z hz _ hi,by rw [h.head]; exact az⟩ (.inl rfl)
    by_cases last : i=n
    · subst i; exact iff_of_true ⟨dis z hz _ hi,by rw [h.tail]; exact bz⟩ (.inr rfl)
    exact iff_of_false (mid z hz i (by omega) (by omega)) (by omega)

lemma OddHoleFree.five (hf : OddHoleFree G) : NoFive G := by
  intro v p q x y vp vq vx vy pq xy px qx py qy
  change ¬G.Adj v p at vp
  change ¬G.Adj v q at vq
  change G.Adj v x at vx
  change G.Adj v y at vy
  have vnp : v ≠ p := by rintro rfl; contradiction
  have vnq : v ≠ q := by rintro rfl; exact vp pq.symm
  have xnq : x ≠ q := by rintro rfl; contradiction
  have xny : x ≠ y := by rintro rfl; contradiction
  have pny : p ≠ y := by rintro rfl; contradiction
  let f (i : ℕ) := if i=0 then v else if i=1 then x else if i=2 then p else
    if i=3 then q else y
  refine hf 5 f (by decide) (by decide) ?_
  intro i j ij jl
  have il : i < 4 := by omega
  interval_cases i <;> interval_cases j <;> first | omega |
    simp [f,vnp,vnq,xnq,xny,pny,vx.ne,vy.ne,pq.ne,px.symm.ne,qy.ne,
      vx,vy,pq,px.symm,qy,vp,vq,xy,asymm_not qx,py]

end Lemmata.PerfectComm.Separator
