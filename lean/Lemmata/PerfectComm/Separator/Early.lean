module

public import Lemmata.PerfectComm.Separator.Card
public import Lemmata.PerfectComm.Separator.Tests
public import Mathlib.Tactic.GCongr

/-! Simultaneous realizations for two positive and two negative tests. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} {G : SimpleGraph V} {p : Input G} {T : Set (Set V)}

lemma small_step [Finite V] (S : Set V) (k : ℕ) :
    (small S (k+1)).ncard ≤ (small S k).ncard + S.ncard.choose (k+1) := by
  rw [← Set.ncard_powerset_ncard S.toFinite]
  refine (Set.ncard_le_ncard ?_).trans (Set.ncard_union_le _ _)
  exact fun x hx => (Nat.eq_or_lt_of_le hx.2).elim (fun e => .inr ⟨hx.1,e⟩)
    (fun l => .inl ⟨hx.1,Nat.le_of_lt_succ l⟩)

lemma small_one [Finite V] (S : Set V) : (small S 1).ncard ≤ S.ncard+1 := by
  have h : (small S 0).ncard ≤ 1 := by
    apply (Set.ncard_le_one (small S 0).toFinite).mpr
    exact fun x hx y hy => ((Set.ncard_eq_zero x.toFinite).mp (by have := hx.2; omega)).trans
      ((Set.ncard_eq_zero y.toFinite).mp (by have := hy.2; omega)).symm
  have h1 : (small S 1).ncard ≤ (small S 0).ncard + S.ncard.choose 1 := small_step S 0
  rw [Nat.choose_one_right] at h1
  omega

lemma small_two [Finite V] (S : Set V) : 2*(small S 2).ncard ≤ (S.ncard+2)^2 := by
  have h := small_step S 1
  rw [Nat.choose_two_right] at h
  have := Nat.mul_le_mul_left S.ncard (Nat.sub_le S.ncard 1)
  nlinarith [small_one S, Nat.div_mul_le_self (S.ncard*(S.ncard-1)) 2]

lemma small_three [Finite V] (S : Set V) (h : 100 ≤ S.ncard) :
    5*(small S 3).ncard ≤ S.ncard^3 := by
  have hc := Nat.choose_succ_right_eq S.ncard 2
  have ht := Nat.choose_succ_right_eq S.ncard 1
  rw [Nat.choose_one_right] at ht
  have he : 2*S.ncard.choose 2 ≤ S.ncard^2 := by
    nlinarith [Nat.mul_le_mul_left S.ncard (Nat.sub_le S.ncard 1)]
  have hf : 6*S.ncard.choose 3 ≤ S.ncard^3 := by
    nlinarith [Nat.mul_le_mul_left (S.ncard.choose 2) (Nat.sub_le S.ncard 2),
      Nat.mul_le_mul_right S.ncard he]
  nlinarith [small_two S,small_step S 2,Nat.mul_le_mul_right (S.ncard^2) h]

def label (p : Input G) := {x | One p 1 (O G x)}

def tests (G : SimpleGraph V) (L : Set (Set V)) :=
  ({∅,Set.univ} : Set (Set V)) ∪ (Set.range (O G) ∪ Set.range (Cl G)) ∪ L

def params (T : Set (Set V)) := small T 2 ×ˢ small (Set.univ : Set V) 2 ×ˢ small (Set.univ : Set V) 2

def early (G : SimpleGraph V) (T : Set (Set V)) : Set (Set V) :=
  ((fun (X,D,R) => U G D ∪ (⋃₀ X ∩ M G R)) '' params T) ∪
  ((fun (X,D,R) => U G D ∪ (⋂₀ X ∩ M G R)) '' params T)

lemma early_size [Finite V] {n : ℕ} (nv : Nat.card V = n) (hn : 2^20 ≤ n)
    {L : Set (Set V)} (hl : L.ncard ≤ n^4) :
    100*(early G (tests G L)).ncard ≤ 26*n^12 := by
  let T := tests G L
  have sz : T.ncard ≤ 2+(n+n)+n^4 := ncard_union (ncard_union (ncard_pair _ _)
    (ncard_union ((ncard_range _).trans_eq nv) ((ncard_range _).trans_eq nv))) hl
  have bound (X : Set (Set V)) (k : ℕ) (hk : 10000*(X.ncard+2) ≤ 10001*k) :
      1000*(small X 2).ncard ≤ 501*k^2 := by nlinarith [small_two X,Nat.pow_le_pow_left hk 2]
  have b1 : 1000*(small T 2).ncard ≤ 501*(n^4)^2 := by
    apply bound
    have a : 100000*n ≤ n^2 := by nlinarith
    have d : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have b2 : 1000*(small (Set.univ : Set V) 2).ncard ≤ 501*n^2 := by
    have h := small_two (Set.univ : Set V)
    rw [Set.ncard_univ,nv] at h
    nlinarith
  have h : (early G T).ncard ≤ (params T).ncard + (params T).ncard :=
    ncard_union (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))
  unfold params at h
  simp only [Set.ncard_prod] at h
  change 100*(early G T).ncard ≤ _
  nlinarith only [h,Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b2),Nat.zero_le (n^12)]

def Pos (p : Input G) (T : Set (Set V)) (X : Set V) := X ∈ T ∧ One p 1 X
def Neg (p : Input G) (T : Set (Set V)) (X : Set V) := X ∈ T ∧ Zero p 1 X

def Realizes (p : Input G) (T : Set (Set V)) :=
  ∀ ⦃X Y Z W⦄, Pos p T X → Pos p T Y → Neg p T Z → Neg p T W →
    ∀ B, B = p.K ∨ B = p.S → ∃ x ∈ B, x ∈ X ∧ x ∈ Y ∧ x ∉ Z ∧ x ∉ W

lemma realizes [Finite V] (ok : ∀ C ∈ early G T, ¬Sep p C) : Realizes p T := by
  rintro X Y Z W ⟨xt,D,ds,sd,d⟩ ⟨yt,E,es,se,e⟩ ⟨zt,R,rk,sr,r⟩ ⟨wt,F,fk,sf,f⟩ B sh
  have pos : p.K ⊆ M G (R ∪ F) := by
    intro x hx y hy
    exact or_iff_not_imp_left.mpr (p.clique hx (hy.elim (fun h => rk h) (fun h => fk h)))
  have neg : ∀ x ∈ p.S, x ∉ U G (D ∪ E) := by
    rintro x hx ⟨y,hy,xy⟩
    exact p.stable hx (hy.elim (fun h => ds h) (fun h => es h)) xy
  have inP (x) (hx : x ∈ p.K) (h : x ∉ U G (D ∪ E)) : x ∈ X ∧ x ∈ Y := by
    constructor
    · by_contra no; obtain ⟨y,hy,xy⟩ := d ⟨hx,no⟩; exact h ⟨y,.inl hy,xy⟩
    · by_contra no; obtain ⟨y,hy,xy⟩ := e ⟨hx,no⟩; exact h ⟨y,.inr hy,xy⟩
  have out (x) (hx : x ∈ p.S) (h : x ∈ M G (R ∪ F)) : x ∉ Z ∧ x ∉ W :=
    ⟨fun z => r x hx z (fun y hy => h y (.inl hy)),fun w => f x hx w (fun y hy => h y (.inr hy))⟩
  have par (I J : Set V) (i : I ∈ T) (j : J ∈ T) : ({I,J},D ∪ E,R ∪ F) ∈ params T :=
    ⟨⟨Set.insert_subset i (Set.singleton_subset_iff.mpr j),ncard_pair _ _⟩,⟨Set.subset_univ _,ncard_union sd se⟩,
      Set.subset_univ _,ncard_union sr sf⟩
  by_contra no
  rcases sh with rfl|rfl
  · apply ok _ (.inl ⟨_,par _ _ zt wt,rfl⟩)
    constructor
    · intro x hx
      by_cases nd : x ∈ U G (D ∪ E)
      · exact .inl nd
      have a := inP x hx nd
      have zw : x ∈ Z ∨ x ∈ W := by by_contra! h; exact no ⟨x,hx,a.1,a.2,h⟩
      exact .inr ⟨by simpa using zw, pos hx⟩
    · rintro x hx (h|⟨h,hm⟩)
      · exact neg x hx h
      · simp at h; exact h.elim (out x hx hm).1 (out x hx hm).2
  · apply ok _ (.inr ⟨_,par _ _ xt yt,rfl⟩)
    constructor
    · intro x hx
      exact or_iff_not_imp_left.mpr fun h => ⟨by simpa using inP x hx h,pos hx⟩
    · rintro x hx (h|⟨h,hm⟩)
      · exact neg x hx h
      · simp at h; exact no ⟨x,hx,h.1,h.2,out x hx hm⟩

end Lemmata.PerfectComm.Separator
