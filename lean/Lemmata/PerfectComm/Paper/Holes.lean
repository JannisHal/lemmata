module

public import Lemmata.PerfectComm.Iterated.Parity
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-! Induced cycles of arbitrary length and the shortest path through a connected core. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical Lemmata.PerfectComm Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {n t : ℕ} {x : ℕ → α} {D : Finset α} {a b : α}

/-- Positions on the cycle are numbered from zero. Complement adjacency also enforces
distinctness for nonconsecutive positions. -/
def InducedCycle (G : SimpleGraph α) (n : ℕ) (x : ℕ → α) : Prop :=
  ∀ i j, i < j → j < n →
    if j = i + 1 ∨ (i = 0 ∧ j + 1 = n) then G.Adj (x i) (x j) else Gᶜ.Adj (x i) (x j)

def NoOddHole (G : SimpleGraph α) : Prop :=
  ∀ n : ℕ, 5 ≤ n → n % 2 = 1 → ∀ x, ¬ InducedCycle G n x

private lemma neighbors (c : InducedCycle G n x) {i j : ℕ} (hi : i < n) (hj : j < n)
    (adj : G.Adj (x i) (x j)) :
    i = j + 1 ∨ j = i + 1 ∨ i = 0 ∧ j + 1 = n ∨ j = 0 ∧ i + 1 = n := by
  rcases lt_trichotomy i j with ij | rfl | ji
  · have h := c i j ij hj
    split at h
    · omega
    · exact (other h adj).elim
  · exact (adj.ne rfl).elim
  · have h := c j i ji hi
    split at h
    · omega
    · exact (other h adj.symm).elim

theorem noOddHole_of_perfect (pg : Perfect G) : NoOddHole G := by
  intro n hn odd x c
  let U := (range n).image x
  have two (K : Finset α) (sub : K ⊆ U) (cl : G.IsClique (K : Set α)) : K.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := two_lt_card.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub ha)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hb)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (sub hd)
    simp only [mem_range] at hi hj hk
    have := neighbors c hi hj (cl ha hb ab)
    have := neighbors c hi hk (cl ha hd ad)
    have := neighbors c hj hk (cl hb hd bd)
    omega
  obtain ⟨f,less,proper⟩ := pg U 2 two
  have mem (i) (hi : i < n) : x i ∈ U := mem_image_of_mem x (mem_range.mpr hi)
  have toggle (i : ℕ) (hi : i < n) : f (x i) = f (x 0) ↔ i % 2 = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lo : i < n := by omega
      have step := c i (i+1) (by omega) hi
      rw [ite_eq_left (Or.inl rfl)] at step
      specialize ih lo
      have := proper _ (mem _ lo) _ (mem _ hi) step
      have := less _ (mem _ lo)
      have := less _ (mem _ hi)
      have := less _ (mem 0 (by omega))
      omega
  have last : n-1 < n := by omega
  have edge := c 0 (n-1) (by omega) last
  rw [ite_eq_left (Or.inr ⟨rfl,by omega⟩)] at edge
  exact proper _ (mem _ last) _ (mem 0 (by omega)) edge.symm ((toggle _ last).mpr (by omega))

namespace Core

/-- An induced path of length t, with both endpoints included. -/
def Segment (G : SimpleGraph α) (t : ℕ) (x : ℕ → α) : Prop :=
  ∀ i j, i < j → j ≤ t → if j = i + 1 then G.Adj (x i) (x j) else Gᶜ.Adj (x i) (x j)

private lemma shortest {β : Type} {F : SimpleGraph β} {u v : β}
    (p : F.Walk u v) (len : p.length = F.dist u v) (i j : ℕ)
    (gap : i + 1 < j) (last : j ≤ p.length) : ¬ F.Adj (p.getVert i) (p.getVert j) := by
  intro edge
  have h := SimpleGraph.dist_le ((p.take i).append ((p.drop j).cons edge))
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length,
    inf_eq_left.mpr (by omega)] at h
  omega

lemma induced_path (conn : (G.induce (D : Set α)).Connected) (ab : a ≠ b)
    (left : ∃ s ∈ D, G.Adj a s) (right : ∃ t ∈ D, G.Adj b t) :
    ∃ t : ℕ, 0 < t ∧ ∃ x, x 0 = a ∧ x t = b ∧ Segment G t x ∧
      ∀ i, 0 < i → i < t → x i ∈ D := by
  obtain ⟨s,hs,as'⟩ := left
  obtain ⟨r,hr,br⟩ := right
  let U : Set α := insert a (insert b (D : Set α))
  let F := G.induce U
  let u : U := ⟨a,by simp [U]⟩
  let v : U := ⟨b,by simp [U]⟩
  let f := (G.induceHomOfLE (show (D : Set α) ⊆ U by intro z hz; simp [U,hz])).toHom
  have mid := (conn.preconnected ⟨s,hs⟩ ⟨r,hr⟩).map f
  have reach : F.Reachable u v :=
    (show F.Adj u (f ⟨s,hs⟩) from as').reachable.trans
      (mid.trans (show F.Adj v (f ⟨r,hr⟩) from br).symm.reachable)
  obtain ⟨p,hp,len⟩ := reach.exists_path_of_dist
  have pos := reach.pos_dist_of_ne (show u ≠ v from fun h => ab (congrArg Subtype.val h))
  refine ⟨p.length,by omega,fun i => (p.getVert i).val,by simp [u],by simp [v],?_,?_⟩
  · intro i j ij last
    split
    next eq =>
      subst j
      exact p.adj_getVert_succ last
    next ne =>
      refine (G.compl_adj ..).mpr ⟨?_,shortest p len i j (by omega) last⟩
      intro eq
      exact ij.ne (hp.getVert_injOn (show i ≤ p.length by omega) last (Subtype.ext eq))
  · intro i lo hi
    have h := (p.getVert i).property
    change (p.getVert i).val ∈ insert a (insert b (D : Set α)) at h
    simp only [Set.mem_insert_iff, mem_coe] at h
    rcases h with ha | hb | h
    · have eq : p.getVert i = u := Subtype.ext ha
      exact (lo.ne' ((hp.getVert_eq_start_iff hi.le).mp eq)).elim
    · have eq : p.getVert i = v := Subtype.ext hb
      exact (hi.ne ((hp.getVert_eq_end_iff hi.le).mp eq)).elim
    · exact h

def extend (x : ℕ → α) (t : ℕ) (y : α) (i : ℕ) := if i ≤ t then x i else y

lemma ext_old (b : α) {i : ℕ} (le : i ≤ t) : extend x t b i = x i := ite_eq_left le
@[simp] lemma ext_new (x : ℕ → α) (t : ℕ) (b : α) : extend x t b (t+1) = b :=
  ite_eq_right (by omega)

lemma Segment.more (seg : Segment G t x) (edge : G.Adj (x t) b)
    (miss : ∀ i, i < t → Gᶜ.Adj (x i) b) : Segment G (t+1) (extend x t b) := by
  intro i j ij last
  rw [ext_old _ (show i ≤ t by omega)]
  by_cases hj : j ≤ t
  · rw [ext_old _ hj]
    exact seg i j ij hj
  have eq : j = t+1 := by omega
  subst j
  rw [ext_new]
  split
  · rwa [show i = t by omega]
  · exact miss i (by omega)

lemma Segment.close (seg : Segment G t x) (first : G.Adj (x 0) b) (last : G.Adj (x t) b)
    (miss : ∀ i, 0 < i → i < t → Gᶜ.Adj (x i) b) :
    InducedCycle G (t+2) (extend x t b) := by
  intro i j ij hj
  rw [ext_old _ (show i ≤ t by omega)]
  by_cases h : j ≤ t
  · rw [ext_old _ h]
    have ne : j+1 ≠ t+2 := by omega
    simp only [ne,and_false,or_false]
    exact seg i j ij h
  have eq : j = t+1 := by omega
  subst j
  rw [ext_new]
  split
  · rcases (show i = 0 ∨ i = t by omega) with rfl | rfl
    · exact first
    · exact last
  · exact miss i (by omega) (by omega)

/-- The two legs of a fork close an induced path through D to cycles of consecutive
lengths t+3 and t+4. Exactly one is an odd hole. -/
theorem excludes_of_connected (no : NoOddHole G) (conn : (G.induce (D : Set α)).Connected) :
    ExcludesFork G D := by
  intro a b f left right
  obtain ⟨t,ht,x,xa,xb,seg,inside⟩ := induced_path conn f.ne left right
  have add {y} (by' : G.Adj y b) (ay : Gᶜ.Adj a y) (dy : ∀ d ∈ D, Gᶜ.Adj d y) :
      Segment G (t+1) (extend x t y) := by
    refine seg.more (by rw [xb]; exact by'.symm) ?_
    intro i hi
    by_cases zero : i = 0
    · rwa [zero,xa]
    · exact dy _ (inside _ (by omega) hi)
  have before {u} (bu : Gᶜ.Adj u b) (du : ∀ d ∈ D, Gᶜ.Adj d u)
      (i) (pos : 0 < i) (le : i ≤ t) : Gᶜ.Adj (x i) u := by
    rcases le.eq_or_lt with rfl | lt
    · rw [xb]
      exact bu.symm
    · exact du _ (inside i pos lt)
  by_cases even : t % 2 = 0
  · obtain ⟨u,v,au,uv,vb,av,ub,du,dv⟩ := f.short
    refine no (t+1+2) (by omega) (by omega) _ ((add vb av dv).close (b:=u) ?_ ?_ ?_)
    · rwa [ext_old _ (Nat.zero_le t),xa]
    · rw [ext_new]
      exact uv.symm
    · intro i pos hi
      rw [ext_old _ (show i ≤ t by omega)]
      exact before ub du i pos (by omega)
  · obtain ⟨u,w,v,au,uw,wv,vb,aw,av,uv,ub,wb,du,dw,dv⟩ := f.long
    have mid : Segment G (t+1+1) (extend (extend x t v) (t+1) w) := by
      refine (add vb av dv).more (by rw [ext_new]; exact wv.symm) ?_
      intro i hi
      rw [ext_old _ (show i ≤ t by omega)]
      by_cases zero : i = 0
      · rwa [zero,xa]
      · exact before wb dw i (by omega) (by omega)
    refine no (t+1+1+2) (by omega) (by omega) _ (mid.close (b:=u) ?_ ?_ ?_)
    · rwa [ext_old _ (Nat.zero_le (t+1)),ext_old _ (Nat.zero_le t),xa]
    · rw [ext_new]
      exact uw.symm
    · intro i pos hi
      rw [ext_old _ (show i ≤ t+1 by omega)]
      by_cases le : i ≤ t
      · rw [ext_old _ le]
        exact before ub du i pos le
      · rw [show i = t+1 by omega,ext_new]
        exact uv.symm

end Core
end Lemmata.PerfectComm.Paper
