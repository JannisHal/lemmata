module

public import Lemmata.TspBounds.Diamond.Orders

/-! Multiplicities of undirected edges. A symmetric matrix counts every edge
in both directions, so `mass` is twice the length. No multiplicity cap. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Diamond
open Finset SimpleGraph

variable {V : Type} {G : SimpleGraph V} {x y : V}

abbrev Load (V : Type) := V → V → ℕ

structure Legal (G : SimpleGraph V) (w : Load V) : Prop where
  sym : ∀ i j, w i j = w j i
  edge : ∀ i j, 0 < w i j → G.Adj i j

def Joined (w : Load V) : Prop :=
  ∀ Q : V → Prop, (∀ i j, 0 < w i j → Q i → Q j) → ∀ i j, Q i → Q j

variable [Fintype V] {w : Load V}

def deg (w : Load V) (i : V) := ∑ j, w i j

def mass (w : Load V) := ∑ i, deg w i

structure Euler (G : SimpleGraph V) (w : Load V) : Prop extends Legal G w where
  joined : Joined w
  even : ∀ i, deg w i % 2 = 0

omit [Fintype V] in
lemma Legal.zero (h : Legal G w) (i) : w i i = 0 :=
  Nat.eq_zero_of_not_pos fun p => (h.edge i i p).ne rfl

lemma part (w : Load V) (i j) : w i j ≤ deg w i :=
  single_le_sum (f := w i) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma Euler.two (h : Euler G w) (i j : V) (hn : i ≠ j) : 2 ≤ deg w i := by
  have p := h.even i
  by_contra! hlt
  have eq := h.joined (fun v => i = v) (by
    rintro u v hv rfl
    have := part w i v
    omega) i j rfl
  exact hn eq

variable [DecidableEq V]

def mult (p : G.Walk x y) : Load V := fun i j => p.edges.count s(i,j)

omit [Fintype V] in
lemma legal_mult (p : G.Walk x y) : Legal G (mult p) := by
  constructor
  · intro i j
    unfold mult
    rw [Sym2.eq_swap (a := i) (b := j)]
  · exact fun _ _ h => p.adj_of_mem_edges (List.count_pos_iff.mp h)

omit [Fintype V] in
private lemma reaches (p : G.Walk x y) (Q : V → Prop)
    (step : ∀ i j, 0 < mult p i j → Q i → Q j) : ∀ i ∈ p.support, Q i ↔ Q x := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have h : 0 < mult (.cons e p) a b := List.count_pos_iff.mpr (by simp)
    have hb : Q b ↔ Q a :=
      ⟨step b a (by rw [(legal_mult (.cons e p)).sym]; exact h),step a b h⟩
    have st : ∀ i j, 0 < mult p i j → Q i → Q j := fun i j hj =>
      step i j (List.count_pos_iff.mpr (List.mem_cons_of_mem _ (List.count_pos_iff.mp hj)))
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hs
    · rfl
    · exact (ih st i hs).trans hb

private lemma mult_step {z : V} (e : G.Adj x z) (p : G.Walk z y) (i : V) :
    deg (mult (.cons e p)) i = deg (mult p) i + (if i = x then 1 else 0) +
      (if i = z then 1 else 0) := by
  simp only [deg,mult,Walk.edges_cons,List.count_cons,beq_iff_eq,Sym2.eq_iff,sum_add_distrib]
  rw [add_assoc]
  congr 1
  by_cases a : i = x
  · subst i; simp [e.ne,e.ne.symm]
  by_cases b : i = z
  · subst i; simp [e.ne,e.ne.symm]
  simp [a,b,Ne.symm a,Ne.symm b]

def Boundary (w : Load V) (x y : V) :=
  ∀ i, (deg w i + (if i = x then 1 else 0) + (if i = y then 1 else 0)) % 2 = 0

private lemma walk_boundary (p : G.Walk x y) : Boundary (mult p) x y := by
  induction p with
  | nil => intro i; simp [deg,mult]; split <;> decide
  | @cons a b c e p ih =>
    intro i
    rw [mult_step]
    have hi := ih i
    split_ifs at hi ⊢ <;> omega

lemma walk_mass (p : G.Walk x y) : mass (mult p) = 2*p.length := by
  induction p with
  | nil => simp [mass,deg,mult]
  | cons e p ih =>
    unfold mass at ih ⊢
    simp only [mult_step,sum_add_distrib,ih,Walk.length_cons]
    simp; omega

theorem of_walk (p : G.Walk x x) (h : Spans p) : Euler G (mult p) := by
  refine ⟨legal_mult p,?_,?_⟩
  · intro Q st i j
    exact ((reaches p Q st i (h i)).trans (reaches p Q st j (h j)).symm).mp
  · intro i
    have := walk_boundary p i
    split_ifs at this <;> omega

/-- Remove one undirected copy at the current endpoint. -/
private lemma take (hw : Legal G w) (hb : Boundary w x y) (hx : deg w x ≠ 0) :
    ∃ (z : V) (d : Load V), G.Adj x z ∧ Legal G d ∧ Boundary d z y ∧
      mass w = mass d + 2 ∧ ∀ i j, w i j ≠ d i j → i = x ∨ i = z := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hx
  have adj := hw.edge x z (Nat.pos_of_ne_zero hz)
  let d : Load V := fun i j => if s(i,j) = s(x,z) then w i j - 1 else w i j
  have row (i) : deg w i = deg d i + (if i = x then 1 else 0) + (if i = z then 1 else 0) := by
    have eq (j) : w i j = d i j + (if i = x ∧ j = z then 1 else 0) +
        (if i = z ∧ j = x then 1 else 0) := by
      by_cases a : i = x ∧ j = z
      · obtain ⟨rfl,rfl⟩ := a; simp [d,adj.ne]; omega
      by_cases b : i = z ∧ j = x
      · obtain ⟨rfl,rfl⟩ := b; simp [d,adj.ne,adj.ne.symm,hw.sym i j] at *; omega
      simp [d,a,b]
    unfold deg
    rw [sum_congr rfl fun j (_ : j ∈ univ) => eq j,sum_add_distrib,sum_add_distrib]
    by_cases h : i = x
    · subst i; simp [adj.ne]
    by_cases k : i = z
    · subst i; simp [adj.ne.symm]
    simp [h,k]
  refine ⟨z,d,adj,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i j
    unfold d
    rw [hw.sym i j,Sym2.eq_swap (a := i) (b := j)]
  · intro i j h
    apply hw.edge i j
    unfold d at h
    split at h <;> omega
  · intro i
    have := hb i
    rw [row] at this
    split_ifs at this ⊢ <;> omega
  · unfold mass
    simp only [row,sum_add_distrib]
    simp
  · intro i j h
    by_contra! he
    exact h (by simp [d,he.1,he.2])

/-- Drain the reached component. After the first step, first drain the trail
back to the destination and then splice the residual circuit at its start. -/
private lemma drain (w : Load V) (x y : V) (hw : Legal G w) (hb : Boundary w x y) :
    ∃ (p : G.Walk x y) (r : Load V), Legal G r ∧ 2*p.length + mass r = mass w ∧
      (∀ i, deg r i % 2 = 0) ∧ (∀ i ∈ p.support, deg r i = 0) ∧
      ∀ i j, w i j ≠ r i j → i ∈ p.support := by
  generalize he : mass w = n
  induction n using Nat.strong_induction_on generalizing w x y with
  | h n ih =>
    by_cases hx : deg w x = 0
    · have hxy : x = y := by
        by_contra hn
        have hv := hb x
        simp [hx,hn] at hv
      subst y
      refine ⟨.nil,w,hw,by simp [he],?_,by simpa using hx,by simp⟩
      intro i
      have := hb i
      split_ifs at this <;> omega
    obtain ⟨z,d,hxz,hd,hb',hsize,hdel⟩ := take hw hb hx
    obtain ⟨b,t,ht,hlen,heven,hzero,hvisit⟩ := ih (mass d) (by omega) d z y hd hb' rfl
    have ht' : Boundary t x x := by
      intro i
      have := heven i
      split_ifs <;> omega
    obtain ⟨a,r,hr,hlen',heven',hzero',hvisit'⟩ := ih (mass t) (by omega) t x x ht ht' rfl
    refine ⟨a.append (.cons hxz b),r,hr,?_,heven',?_,?_⟩
    · rw [Walk.length_append,Walk.length_cons]; omega
    · intro i hi
      by_cases ha : i ∈ a.support
      · exact hzero' i ha
      have hib : i ∈ b.support := by
        have := a.start_mem_support
        rw [Walk.mem_support_append_iff,Walk.support_cons,List.mem_cons] at hi
        grind
      rw [← hzero i hib,deg,deg]
      exact sum_congr rfl fun j _ => by_contra fun h => ha (hvisit' i j (Ne.symm h))
    · intro i j hc
      rw [Walk.mem_support_append_iff,Walk.support_cons,List.mem_cons]
      by_cases e : w i j = d i j
      · by_cases f : d i j = t i j
        · exact .inl (hvisit' i j (by rwa [← f,← e]))
        · exact .inr (.inr (hvisit i j f))
      · rcases hdel i j e with rfl|rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr b.start_mem_support)

theorem to_walk (h : Euler G w) (root : V) :
    ∃ p : G.Walk root root, Spans p ∧ 2*p.length = mass w := by
  have hb : Boundary w root root := by
    intro i
    have := h.even i
    split_ifs <;> omega
  obtain ⟨p,r,hr,hlen,_,hz,ht⟩ := drain w root root h.toLegal hb
  have allv : Spans p := by
    intro v
    refine h.joined (fun i => i ∈ p.support) ?_ root v p.start_mem_support
    intro i j hij hi
    have h0 := (part r i j).trans (hz i hi).le
    exact ht j i (by rw [h.sym j i,hr.sym j i]; omega)
  have he : mass r = 0 := sum_eq_zero fun i _ => hz i (allv i)
  exact ⟨p,allv,by omega⟩

end Lemmata.TspBounds.Diamond
