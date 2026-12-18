module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Split

/-! Simulations and padding to every sufficiently large number of cities. Adding a
new city at distance one preserves soundness at the old absolute bound. Inserting
it into a universally cheap edge increases every encoded cost by exactly one. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.TSP
variable {X Y V W : Type} {F : X → Y → ℝ} {B : ℝ}

/-- `F` is the unnormalized objective to be encoded, not a slack matrix. -/
def Simulates (V : Type) [Fintype V] (F : X → Y → ℝ) (B : ℝ) : Prop :=
  ∃ D : X → Metric12 V, (∀ x T, B ≤ length (D x) T) ∧
    ∀ y, ∃ (T : Tour V) (z : V), ∀ x,
      length (D x) T = Fintype.card V + F x y ∧ (D x).d z (T.val z) = 1

def Metric12.rename (d : Metric12 V) (e : V ≃ W) : Metric12 W :=
  ⟨fun x y => d.d (e.symm x) (e.symm y),fun _ => d.diag _,
    fun _ _ h => d.pos _ _ (e.symm.injective.ne h),fun _ _ => d.symm _ _,
    fun _ _ _ => d.triangle _ _ _,fun _ _ h => d.two _ _ (e.symm.injective.ne h)⟩

variable [Fintype V] [Fintype W]

lemma Simulates.rename (h : Simulates V F B) (e : V ≃ W) : Simulates W F B := by
  obtain ⟨D,hs,he⟩ := h
  refine ⟨fun x => (D x).rename e,?_,?_⟩
  · intro x T
    refine (hs x (T.relabel e.symm)).trans_eq (Fintype.sum_equiv e _ _ ?_)
    intro v
    change (D x).d v (e.symm (T.val (e v))) = (D x).d (e.symm (e v)) (e.symm (T.val (e v)))
    rw [Equiv.symm_apply_apply]
  · intro y
    obtain ⟨T,z,hT⟩ := he y
    refine ⟨T.relabel e,e z,fun x => ?_⟩
    have heq (v) : ((D x).rename e).d (e v) ((T.relabel e).val (e v)) = (D x).d v (T.val v) := by
      change (D x).d (e.symm (e v)) (e.symm (e (T.val (e.symm (e v))))) = _
      simp
    rw [← Fintype.card_congr e,heq z,← (hT x).1]
    exact ⟨(Fintype.sum_equiv e _ _ (fun v => (heq v).symm)).symm,(hT x).2⟩

namespace Padding
abbrev More (V : Type) := V ⊕ Unit
abbrev newCity : More V := .inr ()

def graph (d : Metric12 V) : More V → More V → Prop
  | .inl x,.inl y => d.d x y = 1
  | _,_ => True

def pad (d : Metric12 V) := ofGraph (graph d) (by
  rintro (x|x) (y|y) <;> simp only [graph]; rw [d.symm])

omit [Fintype V] in
@[simp] lemma old (d : Metric12 V) (x y : V) : (pad d).d (.inl x) (.inl y) = d.d x y := by
  by_cases he : x = y
  · subst y; rw [Metric12.diag,d.diag]
  rcases d.two x y he with h|h <;> norm_num [pad,ofGraph,graph,he,h,penalty]

omit [Fintype V] in
@[simp] lemma fresh (d : Metric12 V) (x : V) : (pad d).d newCity (.inl x) = 1 := by
  simp [pad,ofGraph,graph,newCity]

/-- The old directed edge `a → T a` is replaced by `a → new → T a`. -/
structure Splice (T : Tour V) (U : Tour (More V)) (a : V) : Prop where
  arrive : U.val (.inl a) = newCity
  leave : U.val newCity = .inl (T.val a)
  rest : ∀ x, x ≠ a → U.val (.inl x) = .inl (T.val x)

lemma add (T : Tour V) (a : V) : ∃ U, Splice T U a := by
  obtain ⟨U,hin,hout,hrest⟩ := T.insert (fun _ : Unit => a) (by intro x y _; exact Subsingleton.elim ..)
  exact ⟨U,hin (),hout (),fun x hx => hrest x (by rintro ⟨_,rfl⟩; contradiction)⟩

/-- Removing the fresh city from an arbitrary tour gives another *single* cycle. -/
lemma remove [Nonempty V] (U : Tour (More V)) : ∃ T a, Splice T U a := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn := U.property.apply_ne (show (Set.univ : Set (More V)).Nontrivial from
    ⟨.inl v,Set.mem_univ _,newCity,Set.mem_univ _,by simp [newCity]⟩) (Set.mem_univ newCity)
  obtain ⟨a,ha⟩ : ∃ a : V, U.val (.inl a) = newCity := by
    obtain ⟨a,ha⟩ := U.val.surjective newCity
    rcases a with a|⟨⟩
    · exact ⟨a,ha⟩
    · exact (hn ha).elim
  obtain ⟨b,hb⟩ : ∃ b : V, U.val newCity = .inl b := by
    cases h : U.val newCity with
    | inl b => exact ⟨b,rfl⟩
    | inr z => cases z; exact (hn h).elim
  let f : V → V := fun x => Sum.elim id (fun _ => b) (U.val (.inl x))
  have hfa : f a = b := by simp [f,ha,newCity]
  have hrest (x) (hx : x ≠ a) : U.val (.inl x) = .inl (f x) := by
    unfold f; cases h : U.val (.inl x) with
    | inl y => rfl
    | inr y => cases y; exact (hx (Sum.inl.inj (U.val.injective (h.trans ha.symm)))).elim
  have hs : Function.Surjective f := by
    intro y; obtain ⟨z,hz⟩ := U.val.surjective (.inl y)
    rcases z with z|⟨⟩
    · exact ⟨z,by simp [f,hz]⟩
    · exact ⟨a,hfa.trans (Sum.inl.inj (hb.symm.trans hz))⟩
  refine ⟨Tour.ofNext f hs ?_,a,ha,by change _ = Sum.inl (f a); rw [hfa,hb],hrest⟩
  intro p hp x y
  let q := Sum.elim p (fun _ : Unit => p b)
  have hq (z) : q z ↔ q (U.val z) := by
    rcases z with z|⟨⟩
    · by_cases h : z = a
      · subst z; rw [ha]; change p a ↔ p b; rw [← hfa]; exact hp a
      · rw [hrest z h]; exact hp z
    · change p b ↔ q (U.val newCity); rw [hb]; rfl
  exact U.same q hq (.inl x) (.inl y)

lemma cost {T : Tour V} {U : Tour (More V)} {a : V} (h : Splice T U a) (d : Metric12 V) :
    length (pad d) U + d.d a (T.val a) = length d T + 2 := by
  classical
  have he (x : V) : (pad d).d (.inl x) (U.val (.inl x)) =
      d.d x (T.val x) + if x = a then 1 - d.d a (T.val a) else 0 := by
    by_cases hx : x = a
    · subst x; rw [h.arrive,(pad d).symm,fresh,ite_eq_left rfl]; ring
    · rw [h.rest x hx,old,ite_eq_right hx,add_zero]
  rw [length,Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit)]
  change (∑ x, (pad d).d (.inl x) (U.val (.inl x))) + (pad d).d newCity (U.val newCity) + _ = _
  simp only [he,sum_add_distrib,h.leave,fresh,length]
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]; ring
end Padding

lemma Simulates.pad [Nonempty V] (h : Simulates V F B) : Simulates (V ⊕ Unit) F B := by
  obtain ⟨D,hs,he⟩ := h
  refine ⟨fun x => Padding.pad (D x),?_,?_⟩
  · intro x U
    obtain ⟨T,a,ha⟩ := Padding.remove U
    have hl : (D x).d a (T.val a) ≤ 2 := by
      by_cases h : a = T.val a
      · rw [← h,(D x).diag]; norm_num
      rcases (D x).two _ _ h with hh|hh <;> linarith
    linarith only [Padding.cost ha (D x),hs x T,hl]
  · intro y
    obtain ⟨T,a,ha⟩ := he y
    obtain ⟨U,hU⟩ := Padding.add T a
    refine ⟨U,Padding.newCity,fun x => ⟨?_,?_⟩⟩
    · rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one]
      linarith only [Padding.cost hU (D x),(ha x).1,(ha x).2]
    · rw [hU.leave,Padding.fresh]

lemma Simulates.enlarge [Nonempty V] (h : Simulates V F B) {N : ℕ} (hN : Fintype.card V ≤ N) :
    Simulates (Fin N) F B := by
  induction N, hN using Nat.le_induction with
  | base => exact h.rename (Fintype.equivFin V)
  | succ N hN ih =>
    have : NeZero N := ⟨(Fintype.card_pos.trans_le hN).ne'⟩
    exact ih.pad.rename (Fintype.equivFinOfCardEq (by simp))
end LPPCP.TSP
