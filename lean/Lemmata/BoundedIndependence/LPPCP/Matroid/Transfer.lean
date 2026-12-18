module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Split

/-! From separated bit words to minimum-cost and maximum-weight bases. No
surjectivity of the encoding is assumed: we charge *every* basis, but need
hardness only on the transversals coming from the column code. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Filter Real
namespace LPPCP.Bases
variable {X Y : Type} {m d n t : ℕ} {u : X → Cube m} {v : Y → Cube m}

abbrev Ground (m : ℕ) := Fin m × Bool

def pick (z : Cube m) : Fin m ↪ Ground m := ⟨fun i => (i,z i), fun _ _ h => congrArg Prod.fst h⟩

def graph (z : Cube m) : Finset (Ground m) := univ.map (pick z)

@[simp] lemma graph_card (z : Cube m) : (graph z).card = m := by simp [graph]

@[simp] lemma graph_mem (z : Cube m) (i : Fin m) (b : Bool) :
    (i,b) ∈ graph z ↔ z i = b := by
  rw [graph,Finset.mem_map]
  change (∃ j ∈ univ, (j,z j) = (i,b)) ↔ _
  simp

lemma graph_dist (x y : Cube m) : ((graph y \ graph x).card:ℝ) = dist x y := by
  rw [sdiff_eq_filter,show graph y = univ.map (pick y) from rfl,Finset.filter_map,card_map,dist_wt,wt_card]
  congr 2; ext i
  simp only [mem_filter,Function.comp_apply,support,xor,mem_univ,true_and]
  change (i,y i) ∉ graph x ↔ _
  rw [graph_mem]; cases hx : x i <;> cases hy : y i <;> simp [hx,hy]

def centers (u : X → Cube m) := graph ∘ u

lemma pack (hd : d ≤ m) (hs : ∀ i j, i ≠ j → 2*(d:ℝ) ≤ dist (u i) (u j)) :
    Packing (centers u) m d := by
  refine ⟨hd,fun i => graph_card _,fun i j hij => ?_⟩
  have he := hs i j hij; rw [← graph_dist] at he
  have h : 2*d ≤ (graph (u j) \ graph (u i)).card := by exact_mod_cast he
  have ha := card_inter_add_card_sdiff (graph (u j)) (graph (u i))
  rw [graph_card,inter_comm] at ha
  simp only [centers,Function.comp_apply]; omega

lemma transversal (y : Cube m) (hy : ∀ x, (d:ℝ) ≤ dist (u x) y) :
    Allowed (centers u) m d (graph y) := by
  refine ⟨(graph_card y).le,fun i => ?_⟩
  have h := hy i; rw [← graph_dist] at h
  have h' : d ≤ (graph y \ graph (u i)).card := by exact_mod_cast h
  have hk := card_inter_add_card_sdiff (graph y) (graph (u i)); rw [graph_card] at hk
  change (graph y ∩ graph (u i)).card ≤ m - d; omega

/-- The ground has `2*m` elements, and the value is measured on all bases. -/
structure Realization (u : X → Cube m) (v : Y → Cube m) (d : ℕ) where
  M : Matroid (Ground m)
  ground : M.E = Set.univ
  full : ∀ B : Base M, B.val.card = m
  encode : Y → Base M
  exact : ∀ i y, (outside M (centers u) i (encode y):ℝ) = dist (u i) (v y)
  lower : ∀ i B, d ≤ outside M (centers u) i B
  attain : ∀ i, ∃ B, outside M (centers u) i B = d
  rule : ∀ I : Finset (Ground m), M.Indep (I : Set (Ground m)) ↔ Allowed (centers u) m d I

theorem realize [Nonempty Y] (hd : d ≤ m) (hs : ∀ i j, i ≠ j → 2*(d:ℝ) ≤ dist (u i) (u j))
    (hl : ∀ i y, (d:ℝ) ≤ dist (u i) (v y)) (ha : ∀ i, ∃ y, dist (u i) (v y) = d) :
    Nonempty (Realization u v d) := by
  let H := pack hd hs
  have H' (y) := transversal (u := u) (v y) (fun x => hl x y)
  let enc : Y → Base H.matroid := fun y => ⟨graph (v y),H.full (H' y) (graph_card _)⟩
  have he (i y) : (outside H.matroid (centers u) i (enc y):ℝ) = dist (u i) (v y) := graph_dist _ _
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨⟨H.matroid,H.ground,fun B => H.base_size (H' y₀) (graph_card _) B.property,enc,he,
    H.lower (H' y₀) (graph_card _),?_,fun _ => H.indep_iff⟩⟩
  intro i; obtain ⟨y,hy⟩ := ha i
  exact ⟨enc y,by exact_mod_cast (he i y).trans hy⟩

namespace Realization
variable (Q : Realization u v d) {η L : ℝ}

theorem transfer (hr : RankLB (slack u v η) L) : RankLB (gap Q.M (centers u) m η) L := by
  intro r ht
  have he : slack u v η = fun x y => gap Q.M (centers u) m η x (Q.encode y) := by
    funext x y; rw [gap,Q.exact,slack]
  exact hr r (he.symm ▸ ht.restrict id Q.encode)

/-- The same slack is the upper certificate for maximizing the indicator of the cheap set. -/
lemma complement (i : X) (B : Base Q.M) (hm : 0 < m) :
    gap Q.M (centers u) m η i B = 1 - η - ((B.val ∩ centers u i).card:ℝ)/m := by
  have h : ((B.val ∩ centers u i).card:ℝ) + outside Q.M (centers u) i B = m := by
    exact_mod_cast (card_inter_add_card_sdiff B.val (centers u i)).trans (Q.full B)
  rw [gap]; field_simp; linarith

lemma lp [Nonempty Y] {H : ℝ} (hr : RankLB (slack u v η) L) (hl : H+1 ≤ L) :
    Requires (gap Q.M (centers u) m η) H := by
  classical
  let _ : Nonempty (Base Q.M) := Nonempty.map Q.encode inferInstance
  exact (Q.transfer hr).requires hl
end Realization

/-- Works for arbitrary codes or nonlinear separated families with the indicated marginals. -/
theorem from_words {α γ a : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ha : 0 ≤ a) (ha' : a < 1/11) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m d t : ℕ} {η : ℝ},
    0 < m → d ≤ m → α*n ≤ t → γ*(n:ℝ)^(-a) ≤ η → η ≤ (d:ℝ)/m →
    ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {μ : Law X} {ν : Law Y}
      {u : X → Cube m} {v : Y → Cube m}, UniformTo μ u t → UniformTo ν v t →
      (∀ i j, i ≠ j → 2*(d:ℝ) ≤ dist (u i) (u j)) →
      (∀ i y, (d:ℝ) ≤ dist (u i) (v y)) → (∀ i, ∃ y, dist (u i) (v y) = d) →
      ∃ Q : Realization u v d, Requires (gap Q.M (centers u) m η) (exp (c*(n:ℝ)^((1-11*a)/7))) := by
  obtain ⟨c,hc,h⟩ := separated_power hα hγ ha ha'
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,absorb_one hc (by linarith : 0 < (1-11*a)/7)] with n hn hl
  intro m d t η hm hd ht hη he X Y _ _ _ μ ν u v hu hv hs hg ha
  obtain ⟨Q⟩ := realize hd hs hg ha
  have he' := he.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hd))
  exact ⟨Q,Q.lp (hn hm ht hη he' hu hv) hl⟩
end LPPCP.Bases
