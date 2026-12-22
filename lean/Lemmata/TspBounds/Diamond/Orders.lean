module

public import Lemmata.TspBounds.Statement

/-! Relate the entry's permutation optimum to actual closed spanning walks.
The city type need not be `Fin n`; any labeling gives the same optimum. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Diamond
open Finset SimpleGraph

variable {V : Type} {G : SimpleGraph V} {x y : V} {n : ℕ}

def Spans (p : G.Walk x y) : Prop := ∀ v, v ∈ p.support

def value (G : SimpleGraph V) (e : Fin n ≃ V) : ℝ :=
  optimum (fun i j => (G.dist (e i) (e j) : ℝ))

def via (G : SimpleGraph V) (x : V) : List V → V → ℕ
  | [], y => G.dist x y
  | z :: zs, y => G.dist x z + via G z zs y

private lemma chain (G : SimpleGraph V) (f : Fin (n+1) → V) (y : V) :
    via G (f 0) (List.ofFn fun i : Fin n => f i.succ) y =
      (∑ i : Fin n, G.dist (f i.castSucc) (f i.succ)) + G.dist (f (Fin.last n)) y := by
  induction n with
  | zero => simp [via]
  | succ n ih =>
    rw [List.ofFn_succ,via,Fin.sum_univ_succ,add_assoc (G.dist _ _)]
    exact congrArg (G.dist (f 0) (f (0 : Fin (n+1)).succ) + ·) (ih (fun i => f i.succ))

private lemma cycle_price (G : SimpleGraph V) (e : Fin (n+1) ≃ V) (π : Equiv.Perm (Fin (n+1))) :
    cost (fun i j => (G.dist (e i) (e j) : ℝ)) π =
      (via G (e (π 0)) (List.ofFn fun i : Fin n => e (π i.succ)) (e (π 0)) : ℝ) := by
  rw [chain G (fun i => e (π i)),cost,Fin.sum_univ_castSucc,finRotate_last]
  push_cast
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]

private lemma visit (hc : G.Connected) (l : List V) (x y : V) :
    ∃ p : G.Walk x y, p.length = via G x l y ∧ ∀ z ∈ l, z ∈ p.support := by
  induction l generalizing x with
  | nil =>
    obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
    exact ⟨p,hp,by simp⟩
  | cons u l ih =>
    obtain ⟨p,hp⟩ := (hc x u).exists_walk_length_eq_dist
    obtain ⟨q,hq,hmem⟩ := ih u
    refine ⟨p.append q,by rw [Walk.length_append,hp,hq,via],?_⟩
    intro z hz
    rw [Walk.mem_support_append_iff]
    rcases List.mem_cons.mp hz with rfl|h
    · exact .inl p.end_mem_support
    · exact .inr (hmem z h)

theorem realize (hc : G.Connected) (e : Fin n ≃ V) :
    ∃ (x : V) (p : G.Walk x x), Spans p ∧ (p.length : ℝ) = value G e := by
  cases n with
  | zero => exact (Fin.elim0 (e.symm hc.nonempty.some))
  | succ n =>
    obtain ⟨π,_,hπ⟩ := exists_mem_eq_inf' (univ_nonempty (α := Equiv.Perm (Fin (n+1))))
      (cost (fun i j => (G.dist (e i) (e j) : ℝ)))
    let x := e (π 0)
    obtain ⟨p,hp,hm⟩ := visit hc (List.ofFn fun i : Fin n => e (π i.succ)) x x
    refine ⟨x,p,?_,by rw [value,optimum,hπ,cycle_price,hp]⟩
    intro v
    obtain ⟨i,rfl⟩ := (π.trans e).surjective v
    refine Fin.cases p.start_mem_support (fun j => hm _ ?_) i
    exact List.mem_ofFn.mpr ⟨j,rfl⟩

private lemma via_mono (hc : G.Connected) {a b : List V} (h : a.Sublist b) (x y : V) :
    via G x a y ≤ via G x b y := by
  induction h generalizing x with
  | slnil => exact le_rfl
  | @cons a b z _ ih =>
    have step : via G x a y ≤ G.dist x z + via G z a y := by
      cases a with
      | nil => exact hc.dist_triangle
      | cons u a =>
        simp only [via, ← add_assoc]
        exact Nat.add_le_add_right hc.dist_triangle _
    exact step.trans (Nat.add_le_add_left (ih z) _)
  | cons_cons z _ ih => exact Nat.add_le_add_left (ih z) _

private lemma price_support (p : G.Walk x y) : via G x p.support y = p.length := by
  induction p with
  | nil => simp [via]
  | @cons x z y h p ih =>
    have e : ∃ t, p.support = z :: t := by
      cases p <;> simp
    obtain ⟨t,ht⟩ := e
    rw [ht,via,dist_self,zero_add] at ih
    simp [via,ht,ih,dist_eq_one_iff_adj.mpr h,add_comm]

theorem shortcut (hc : G.Connected) (e : Fin n ≃ V) (p : G.Walk x x) (h : Spans p) :
    value G e ≤ (p.length : ℝ) := by
  classical
  let l := (p.support.filter (fun v => decide (v ≠ x))).dedup
  have sub : l.Sublist p.support := (List.dedup_sublist _).trans List.filter_sublist
  have price := (via_mono hc sub x x).trans (price_support p).le
  have nd : (x :: l).Nodup := List.nodup_cons.mpr ⟨by simp [l], List.nodup_dedup _⟩
  have allv (v : V) : v ∈ x :: l := by by_cases hv : v = x <;> simp [hv,l,h v]
  let f := Equiv.ofBijective (x :: l).get
    ⟨List.nodup_iff_injective_get.mp nd,fun v => List.mem_iff_get.mp (allv v)⟩
  have len : n = l.length + 1 := by
    simpa using Fintype.card_congr (e.trans f.symm)
  subst n
  let π := f.trans e.symm
  refine (inf'_le (cost (fun i j => (G.dist (e i) (e j) : ℝ))) (mem_univ π)).trans ?_
  rw [cycle_price]
  have he (i) : e (π i) = f i := e.apply_symm_apply _
  simp only [he]
  change (via G x (List.ofFn l.get) x : ℝ) ≤ _
  rw [List.ofFn_get]
  exact_mod_cast price

end Lemmata.TspBounds.Diamond
