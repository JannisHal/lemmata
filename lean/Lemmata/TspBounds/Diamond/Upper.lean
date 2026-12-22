module

public import Lemmata.TspBounds.Diamond.Split

/-! Lift a spanning walk. Keep the exterior multiplicities, use 0–1–2–3
in the odd case and 0–1–3–2–0 in the even case. Both choices are connected. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Diamond
open Finset SimpleGraph Lemmata.BoundedIndependence.FixedHost.Rank.Graphic

variable {V : Type} {G : SimpleGraph V} {P : Stretch V} {w : Load V} {i : V}

def link (k a b : ℕ) : ℕ :=
  if ((a+1=b ∨ b+1=a) ∧ (a+b ≠ 3 ∨ k%2=1)) ∨ ((a+2=b ∨ b+2=a) ∧ k%2=0)
  then 1 else 0

lemma link_sym (k a b) : link k a b = link k b a := by
  unfold link; split_ifs <;> omega

variable [DecidableEq V]

def lift (P : Stretch V) (w : Load V) : Load P.City := fun x y =>
  if x.1 = y.1 then link (w x.1 (P.l x.1)) x.2.val y.2.val
  else if x = P.port x.1 y.1 ∧ y = P.port y.1 x.1 then w x.1 y.1 else 0

lemma outer_lift (P : Stretch V) (h : Legal G w) : outer P (lift P w) = w := by
  funext i j
  by_cases hn : i = j
  · subst j; simp [outer,lift,h.zero,link]
  simp [outer,lift,hn]

lemma link_at (hi : P.gap i = 3) (a b : Fin 4) :
    lift P w (pt P hi a) (pt P hi b) = link (w i (P.l i)) a.val b.val := by
  simp [lift,pt]

variable [Fintype V]

lemma legal_lift (s : Plan G P) (h : Legal G w) : Legal (P.graph G true) (lift P w) := by
  constructor
  · intro x y
    by_cases hn : x.1 = y.1
    · rw [lift,lift,ite_eq_left hn,ite_eq_left hn.symm,link_sym]
      have eq := congrArg (fun u => w u (P.l u)) hn
      exact congrArg (fun k => link k y.2.val x.2.val) eq
    simp [lift,hn,Ne.symm hn,and_comm,h.sym x.1 y.1]
  intro x y hp
  unfold lift at hp
  split at hp
  next hx =>
    unfold link at hp
    split at hp
    next ha =>
      rcases ha with ⟨step,_⟩|⟨step,_⟩
      · exact P.inside ⟨hx,step⟩
      have h1 := x.2.isLt
      have h2 := y.2.isLt
      have eq := congrArg P.gap hx
      have := s.cases x.1
      exact .inr (.inr ⟨rfl,hx,2,le_rfl,by omega,step⟩)
    contradiction
  split at hp
  next ext => exact .inl ⟨h.edge _ _ hp,ext⟩
  contradiction

lemma pair_parity (s : Plan G P) (h : Euler G w) (hi : P.gap i = 3) :
    w i (P.l i) % 2 = w i (P.r i) % 2 ∧
      ((∀ j, w i j % 2 = 0) ↔ w i (P.l i) % 2 = 0) := by
  have pos : 0 < P.gap i := by omega
  have zero (j) (hj : j ∉ ({P.l i,P.r i} : Finset V)) : w i j = 0 :=
    Nat.eq_zero_of_not_pos fun hp => hj (by simpa using (s.fits.neighbors i pos j).mp (h.edge i j hp))
  have sum : deg w i = w i (P.l i) + w i (P.r i) := by
    rw [deg,← sum_subset (subset_univ ({P.l i,P.r i} : Finset V)) (fun j _ hj => zero j hj),
      sum_pair (s.fits.distinct i pos)]
  have he := h.even i
  have same : w i (P.l i) % 2 = w i (P.r i) % 2 := by omega
  refine ⟨same,fun a => a _,?_⟩
  intro a j
  by_cases hj : j ∈ ({P.l i,P.r i} : Finset V)
  · simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> omega
  rw [zero j hj]

private lemma link_even (k l : ℕ) (hk : k % 2 = l % 2) (a : Fin 4) :
    (link k a.val 0 + link k a.val 1 + link k a.val 2 + link k a.val 3 +
      ((if a.val = 0 then k else 0) + if a.val = 3 then l else 0)) % 2 = 0 := by
  by_cases h0 : k%2=0
  · have h1 : k%2 ≠ 1 := by omega
    fin_cases a <;> norm_num [link,h0,h1]
    omega
  have h1 : k%2=1 := by omega
  fin_cases a <;> norm_num [link,h0,h1] <;> omega

lemma lift_even (s : Plan G P) (h : Euler G w) (x : P.City) : deg (lift P w) x % 2 = 0 := by
  have hz := legal_lift s h.toLegal
  rcases s.cases x.1 with hx|hx
  · have hf := fibre hz x.1
    rw [outer_lift P h.toLegal,inside_small hz hx,zero_add,
      Fintype.sum_eq_single (f := fun a => deg (lift P w) (⟨x.1,a⟩ : P.City)) x.2] at hf
    · exact (congrArg (· % 2) hf).trans (h.even x.1)
    · intro a ha
      have := a.isLt
      have := x.2.isLt
      exact (ha (Fin.ext (by omega))).elim
  refine every (Q := fun y => deg (lift P w) y % 2 = 0) hx ?_ x rfl
  intro a
  rw [row_split hz,outer_lift P h.toLegal,exit_pair s h.toLegal (pt P hx a) hx]
  have rr := inner_row (lift P w) hx a
  dsimp only at rr
  simp only [link_at] at rr
  exact (congrArg (fun n => (n + ((if a.val = 0 then w x.1 (P.l x.1) else 0) +
    if a.val = 3 then w x.1 (P.r x.1) else 0)) % 2) rr).trans
      (link_even _ _ (pair_parity s h hx).1 a)

private lemma link_join (k : ℕ) (Q : Fin 4 → Prop)
    (st : ∀ a b, 0 < link k a.val b.val → (Q a ↔ Q b)) (a : Fin 4) : Q a ↔ Q 0 := by
  have h01 := st 0 1 (by simp [link])
  have h23 := st 2 3 (by norm_num [link])
  have h02 : Q 0 ↔ Q 2 := by
    by_cases h : k%2=0
    · exact st 0 2 (by norm_num [link,h])
    exact h01.trans (st 1 2 (by norm_num [link,show k%2=1 by omega]))
  fin_cases a
  · exact Iff.rfl
  · exact h01.symm
  · exact h02.symm
  · exact (h02.trans h23).symm

lemma lift_joined (s : Plan G P) (h : Euler G w) : Joined (lift P w) := by
  intro Q st x y
  have at_start (v : P.City) : Q v ↔ Q (P.start v.1) := by
    rcases s.cases v.1 with hv|hv
    · exact iff_of_eq (congrArg Q (P.same hv rfl))
    refine every (Q := fun u => Q u ↔ Q (P.start v.1)) hv ?_ v rfl
    intro a
    refine link_join (w v.1 (P.l v.1)) (fun b => Q (pt P hv b)) ?_ a
    intro b c he
    have hb : 0 < lift P w (pt P hv b) (pt P hv c) := by rwa [link_at]
    exact ⟨st _ _ hb,st _ _ (by rw [(legal_lift s h.toLegal).sym]; exact hb)⟩
  intro hx
  refine (at_start y).mpr (h.joined (fun i => Q (P.start i)) ?_ x.1 y.1 ((at_start x).mp hx))
  intro i j he hi
  have hh : 0 < outer P (lift P w) i j := by rwa [outer_lift P h.toLegal]
  exact (at_start (P.port j i)).mp (st _ _ hh ((at_start (P.port i j)).mpr hi))

lemma lifted (s : Plan G P) (h : Euler G w) : Euler (P.graph G true) (lift P w) :=
  ⟨legal_lift s h.toLegal,lift_joined s h,lift_even s h⟩

lemma fee (s : Plan G P) (h : Euler G w) :
    (∑ i, inside P (lift P w) i) = 2 * (3 * (twos G).card + extra G w) := by
  classical
  have eq (i) : inside P (lift P w) i =
      if i ∈ twos G then 2 * (3 + if ∀ j, w i j % 2 = 0 then 1 else 0) else 0 := by
    split
    next hi =>
      have hg := s.large i hi
      rw [inside_four (legal_lift s h.toLegal) hg]
      simp only [link_at,(pair_parity s h hg).2]
      by_cases h0 : w i (P.l i) % 2 = 0
      · norm_num [link,h0]
      · norm_num [link,h0,show w i (P.l i) % 2 = 1 by omega]
    next hi => exact inside_small (legal_lift s h.toLegal) (s.small i hi)
  simp only [eq,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,sum_add_distrib,
    sum_const,smul_eq_mul,extra]
  rw [mul_comm (twos G).card]
  simp

/-- The extra count includes every degree-two city with two even incident
multiplicities. This does not assume that one of those edges was omitted. -/
theorem expand (s : Plan G P) {x : V} (p : G.Walk x x) (hp : Spans p) :
    ∃ q : (P.graph G true).Walk (P.start x) (P.start x), Spans q ∧
      q.length = p.length + 3 * (twos G).card + extra G (mult p) := by
  have h := of_walk p hp
  have hh := lifted s h
  obtain ⟨q,hq,eq⟩ := to_walk hh (P.start x)
  rw [total hh.toLegal,fee s h,outer_lift P h.toLegal,walk_mass] at eq
  exact ⟨q,hq,by omega⟩

end Lemmata.TspBounds.Diamond
