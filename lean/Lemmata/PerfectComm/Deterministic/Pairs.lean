module

public import Lemmata.PerfectComm.Deterministic.Bins

@[expose] public section

/-! A constructive version of the fixed-scale pair argument of
PerfectComm.Weighted.Rodl. At most three neighborhood restrictions
are needed for the search. No powerset search is involved. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Weak
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type} [Labels α] {G : SimpleGraph α} {w : α → ℝ} {U X Y : Finset α}
  {k l s : ℝ} {L : Finset (Finset α)}

def Pair (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (k s : ℝ)
    (L : Finset (Finset α)) :=
  ∃ X ∈ L, X ⊆ U ∧ ∃ Y ∈ L, Y ⊆ U ∧ Disjoint X Y ∧ k*s ≤ Weighted.mass w X ∧ k*s ≤ Weighted.mass w Y ∧
    (∀ x ∈ X, deg G w Y x ≤ s) ∧ (∀ y ∈ Y, deg G w X y ≤ s)

def sides (G : SimpleGraph α) (w : α → ℝ) (U Y : Finset α) (k l s : ℝ) :
    Finset (Finset α) :=
  let A := trim w (2*k*s) (U.filter fun x => deg G w Y x < l*s)
  let B := Y.filter fun y => s/(3*k) < deg G w A y
  let D := trim w (k*s) (Y \ (A ∪ B))
  let E := A.filter fun x => s < deg G w D x
  {A \ E,D}

def scale (k l : ℝ) := 100*k*k*(l+1)

theorem scale_lb (hk : 1 ≤ k) (hl : 1 ≤ l) : 8*k + l ≤ scale k l := by
  unfold scale
  have hp : 0 ≤ k := by linarith
  have lower := mul_le_mul_of_nonneg_left hk hp
  have hl' := mul_le_mul_of_nonneg_right (show 1 ≤ k*k by linarith) (by linarith : 0 ≤ l)
  linarith

/-- A large set of vertices with too few neighbors in a large pool yields
a pair with small maximum cross degrees in both directions. -/
private lemma few_bad (nn : NN w) (atom : ∀ x ∈ U, w x ≤ s) (ps : 0 < s)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (yu : Y ⊆ U) (hy : scale k l * s ≤ Weighted.mass w Y)
    (provides : sides G w U Y k l s ⊆ L) (no : ¬Pair G w U k s L) :
    Weighted.mass w (U.filter (fun x => deg G w Y x < l*s)) < 2*k*s := by
  have pk : 0 < k := by linarith
  have ks := mul_le_mul_of_nonneg_right hk ps.le
  by_contra! many
  let A := trim w (2*k*s) (U.filter fun x => deg G w Y x < l*s)
  obtain ⟨ab,al,ar⟩ := trim_ok (by positivity) many (fun x hx => atom x (mem_filter.mp hx).1)
  have au : A ⊆ U := ab.trans (filter_subset ..)
  change 2*k*s ≤ Weighted.mass w A at al
  change Weighted.mass w A ≤ _ at ar
  have asz : Weighted.mass w A ≤ 3*k*s := by linarith
  have cross (x) (hx : x ∈ A) : deg G w Y x ≤ l*s := (mem_filter.mp (ab hx)).2.le
  let B := Y.filter (fun y => s/(3*k) < deg G w A y)
  have by' : B ⊆ Y := filter_subset ..
  have bsz : Weighted.mass w B ≤ 9*k*k*l*s := by
    have h := nn.cross (G:=G) (U:=B) (V:=A) (d:=s/(3*k)) (e:=l*s)
      (fun y yh => (mem_filter.mp yh).2.le)
      (fun x hx => (nn.dmono G by' x).trans (cross x hx))
    have he := h.trans (mul_le_mul_of_nonneg_right asz (mul_nonneg (by linarith) ps.le))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 3*k)] at he
    apply le_of_mul_le_mul_right _ ps
    linarith only [he]
  let T := Y \ (A ∪ B)
  have tm : k*s ≤ Weighted.mass w T := by
    have big := mul_le_mul_of_nonneg_right
      (show 4*k + 9*k*k*l ≤ scale k l by
        unfold scale
        have hh := mul_le_mul_of_nonneg_left hk pk.le
        have hh' : 0 ≤ k*k*l := mul_nonneg (by positivity) (by linarith)
        linarith) ps.le
    dsimp [T]
    linarith only [hy,big,nn.diff Y (A ∪ B),nn.join A B,bsz,asz]
  have tu : T ⊆ U := sdiff_subset.trans yu
  let D := trim w (k*s) T
  obtain ⟨dt,dl,dr⟩ := trim_ok (by positivity) tm (fun x hx => atom x (tu hx))
  change k*s ≤ Weighted.mass w D at dl
  change Weighted.mass w D ≤ _ at dr
  have da (y) (hy' : y ∈ D) : deg G w A y ≤ s/(3*k) := by
    obtain ⟨yy,h⟩ := mem_sdiff.mp (dt hy')
    exact le_of_not_gt fun hgt => h (mem_union.mpr (.inr (mem_filter.mpr ⟨yy,hgt⟩)))
  let E := A.filter (fun x => s < deg G w D x)
  have ea : E ⊆ A := filter_subset ..
  have esz : Weighted.mass w E ≤ s := by
    have h := nn.cross (G:=G) (U:=E) (V:=D) (d:=s) (e:=s/(3*k))
      (fun _ he => (mem_filter.mp he).2.le) (fun y hd => (nn.dmono G ea y).trans (da y hd))
    have hd := mul_le_mul_of_nonneg_right (show Weighted.mass w D ≤ 3*k*s by linarith)
      (by positivity : 0 ≤ s/(3*k))
    apply le_of_mul_le_mul_right _ ps
    exact (h.trans hd).trans_eq (by field_simp)
  apply no
  change ({A \ E,D} : Finset (Finset α)) ⊆ L at provides
  refine ⟨A \ E,provides (by simp),sdiff_subset.trans au,D,provides (by simp),dt.trans tu,?_,?_,dl,?_,?_⟩
  · apply disjoint_left.mpr
    intro x ha hd
    exact (mem_sdiff.mp (dt hd)).2 (mem_union.mpr (.inl (mem_sdiff.mp ha).1))
  · linarith only [nn.diff A E,esz,ks,al]
  · intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun ht => hn (mem_filter.mpr ⟨ha,ht⟩)
  · intro y hd
    refine (nn.dmono G sdiff_subset y).trans ((da y hd).trans ?_)
    rw [div_le_iff₀ (by positivity : 0 < 3*k)]
    linarith

private lemma pick_four (nn : NN w) (atom : ∀ x ∈ U, w x ≤ s) (ps : 0 < s)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hx : scale k l * s ≤ Weighted.mass w X)
    (xu : X ⊆ U) (A B C D : SimpleGraph α)
    (a b c d : Finset α)
    (h₁ : a ⊆ U) (h₂ : b ⊆ U) (h₃ : c ⊆ U) (h₄ : d ⊆ U)
    (p₁ : scale k l * s ≤ Weighted.mass w a) (p₂ : scale k l * s ≤ Weighted.mass w b)
    (p₃ : scale k l * s ≤ Weighted.mass w c) (p₄ : scale k l * s ≤ Weighted.mass w d)
    (t₁ : sides A w U a k l s ⊆ L) (t₂ : sides B w U b k l s ⊆ L)
    (t₃ : sides C w U c k l s ⊆ L) (t₄ : sides D w U d k l s ⊆ L)
    (n₁ : ¬Pair A w U k s L) (n₂ : ¬Pair B w U k s L)
    (n₃ : ¬Pair C w U k s L) (n₄ : ¬Pair D w U k s L) :
    ∃ x ∈ X, l*s ≤ deg A w a x ∧ l*s ≤ deg B w b x ∧
      l*s ≤ deg C w c x ∧ l*s ≤ deg D w d x := by
  by_contra! h
  let bad (F : SimpleGraph α) (V : Finset α) := U.filter fun x => deg F w V x < l*s
  have sub : X ⊆ (bad A a ∪ bad B b) ∪ (bad C c ∪ bad D d) := by
    intro x hxx
    simp only [bad,mem_union,mem_filter,xu hxx,true_and]
    by_cases hA : deg A w a x < l*s
    · exact .inl (.inl hA)
    by_cases hB : deg B w b x < l*s
    · exact .inl (.inr hB)
    by_cases hC : deg C w c x < l*s
    · exact .inr (.inl hC)
    exact .inr (.inr (h x hxx (le_of_not_gt hA) (le_of_not_gt hB) (le_of_not_gt hC)))
  have he := nn.cover sub
  have big := mul_le_mul_of_nonneg_right
    (show 8*k ≤ scale k l by linarith [scale_lb hk hl]) ps.le
  have lo := he.trans (add_le_add (nn.join _ _) (nn.join _ _))
  dsimp only [bad] at lo
  linarith only [lo,hx,big,few_bad nn atom ps hk hl h₁ p₁ t₁ n₁,
    few_bad nn atom ps hk hl h₂ p₂ t₂ n₂,few_bad nn atom ps hk hl h₃ p₃ t₃ n₃,
    few_bad nn atom ps hk hl h₄ p₄ t₄ n₄]

def tower (k : ℝ) := scale k (scale k (scale k (scale k 1)))

def levels (k : ℝ) : Finset ℝ :=
  {1,scale k 1,scale k (scale k 1),scale k (scale k (scale k 1))}

def balls (G : SimpleGraph α) (U : Finset α) : ℕ → Finset (Finset α)
  | 0 => {U}
  | n+1 =>
      let I := balls G U n
      I ∪ (I ×ˢ U).biUnion fun t => {nbr G t.1 t.2,nbr Gᶜ t.1 t.2}

def pool (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (k s : ℝ) :=
  (balls G U 3 ×ˢ levels k).biUnion fun t =>
    sides G w U t.1 k t.2 s ∪ sides Gᶜ w U t.1 k t.2 s

omit [Labels α] in
lemma add_ball {n : ℕ} (h : X ∈ balls G U n) {v : α} (hu : v ∈ U) :
    nbr G X v ∈ balls G U (n+1) ∧ nbr Gᶜ X v ∈ balls G U (n+1) := by
  rw [balls]
  exact ⟨mem_union.mpr (.inr (mem_biUnion.mpr
    ⟨(X,v),mem_product.mpr ⟨h,hu⟩,mem_insert_self ..⟩)),mem_union.mpr
      (.inr (mem_biUnion.mpr ⟨(X,v),mem_product.mpr ⟨h,hu⟩,mem_insert_of_mem (mem_singleton_self _)⟩))⟩

omit [Labels α] in
lemma balls_mono {n r : ℕ} (h : n ≤ r) : balls G U n ⊆ balls G U r := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    rw [balls]
    exact ih.trans subset_union_left

lemma provide {n : ℕ} (X : Finset α) (hx : X ∈ balls G U n) (hn : n ≤ 3) (hl : l ∈ levels k)
    (w : α → ℝ) (s : ℝ) :
    sides G w U X k l s ⊆ pool G w U k s ∧ sides Gᶜ w U X k l s ⊆ pool G w U k s := by
  have sm : sides G w U X k l s ∪ sides Gᶜ w U X k l s ⊆ pool G w U k s :=
    fun _ hi => mem_biUnion.mpr ⟨(X,l),mem_product.mpr ⟨balls_mono hn hx,hl⟩,hi⟩
  exact ⟨subset_union_left.trans sm,subset_union_right.trans sm⟩

theorem pair_step (h : No5 G) (nn : NN w) (atom : ∀ x ∈ U, w x ≤ s) (ps : 0 < s)
    (hk : 1 ≤ k) (hu : tower k * s ≤ Weighted.mass w U) :
    Pair G w U k s (pool G w U k s) ∨ Pair Gᶜ w U k s (pool G w U k s) := by
  by_contra! hn
  obtain ⟨nr,nb⟩ := hn
  have step {t} (ht : 1 ≤ t) : 1 ≤ scale k t := by linarith [scale_lb hk ht]
  have h1 := step (le_refl 1)
  have h2 := step h1
  have h3 := step h2
  have b0 : U ∈ balls G U 0 := by simp [balls]
  have z0 := provide U b0 (by decide)
    (show scale k (scale k (scale k 1)) ∈ levels k by simp [levels]) w s
  obtain ⟨a,ha,a2,a3,a4,a5⟩ := pick_four nn atom ps hk h3 hu le_rfl
    G Gᶜ Gᶜ G U U U U le_rfl le_rfl le_rfl le_rfl hu hu hu hu z0.1 z0.2 z0.2 z0.1 nr nb nb nr
  let V₂ := nbr G U a
  let V₃ := nbr Gᶜ U a
  have s2 : V₂ ⊆ U := nbr_sub ..
  have s3 : V₃ ⊆ U := nbr_sub ..
  have l1 : scale k (scale k 1) ∈ levels k := by simp [levels]
  have z2 := provide V₂ (add_ball b0 ha).1 (by decide) l1 w s
  have z3 := provide V₃ (add_ball b0 ha).2 (by decide) l1 w s
  obtain ⟨b,hb,b3,b4,b5,_⟩ := pick_four nn atom ps hk h2 a2 s2
    G Gᶜ Gᶜ Gᶜ V₃ V₃ V₂ V₂ s3 s3 s2 s2 a3 a4 a5 a5 z3.1 z3.2 z2.2 z2.2 nr nb nb nb
  let W₃ := nbr G V₃ b
  let W₄ := nbr Gᶜ V₃ b
  let W₅ := nbr Gᶜ V₂ b
  have t3 : W₃ ⊆ U := (nbr_sub ..).trans s3
  have t4 : W₄ ⊆ U := (nbr_sub ..).trans s3
  have t5 : W₅ ⊆ U := (nbr_sub ..).trans s2
  have l2 : scale k 1 ∈ levels k := by simp [levels]
  have u4 := (add_ball (add_ball b0 ha).2 (s2 hb)).2
  have u5 := (add_ball (add_ball b0 ha).1 (s2 hb)).2
  have z4 := provide W₄ u4 (by decide) l2 w s
  have z5 := provide W₅ u5 (by decide) l2 w s
  obtain ⟨c,hc,c4,c5,_,_⟩ := pick_four nn atom ps hk h1 b3 t3
    G Gᶜ G Gᶜ W₄ W₅ W₄ W₅ t4 t5 t4 t5 b4 b5 b4 b5 z4.1 z5.2 z4.1 z5.2 nr nb nr nb
  let Z₄ := nbr G W₄ c
  let Z₅ := nbr Gᶜ W₅ c
  have r4 : Z₄ ⊆ U := (nbr_sub ..).trans t4
  have r5 : Z₅ ⊆ U := (nbr_sub ..).trans t5
  have z := (provide Z₅ (add_ball u5 (t3 hc)).2 (by decide)
    (show (1:ℝ) ∈ levels k by simp [levels]) w s).1
  obtain ⟨d,hd,d5,_,_,_⟩ := pick_four nn atom ps hk (le_refl 1) c4 r4
    G G G G Z₅ Z₅ Z₅ Z₅ r5 r5 r5 r5 c5 c5 c5 c5 z z z z nr nr nr nr
  obtain ⟨e,he,de⟩ := pos_nbr (lt_of_lt_of_le (by simpa using ps : 0 < 1*s) d5)
  simp only [V₂,V₃,W₄,W₅,Z₅,mem_nbr] at hb hc hd he
  exact h a b c d e hb.2 hc.2 hd.2 de he.1.1.2.symm hc.1.2 hd.1.2 he.2
    hd.1.1.2.symm he.1.2.symm

end Lemmata.PerfectComm.StabGen.Weak
