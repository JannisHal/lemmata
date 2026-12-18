module

public import Lemmata.PerfectComm.Paper.High
public import Lemmata.PerfectComm.Deterministic.Slot

@[expose] public section

/-! A root can be retained as an isolated vertex. We recover the root and covering
centers by finite minimization over sets of size at most one and ten respectively.
Thus they need no extra bits, even if several descriptions give the same answer. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper.Index
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {T A S R D : Finset α} {w : α → ℝ}
  {W q z : ℝ} {e k : ℕ}

lemma nine_stars (nn : NN w) (pz : 0 ≤ z) (pack : Pack (Border.Part G w T z) 9 S) :
    ∃ B ⊆ T, B.card ≤ 9 ∧ Weighted.mass w (S \ shadow G T B) ≤ 18*z := by
  obtain ⟨L,sl,ok,rfl⟩ := pack
  suffices hh : ∃ B ⊆ T, B.card ≤ L.card ∧
      Weighted.mass w (L.biUnion id \ shadow G T B) ≤ L.card * (2*z) by
    obtain ⟨B,bt,bs,bd⟩ := hh
    have sr : (L.card:ℝ) ≤ 9 := by exact_mod_cast sl
    exact ⟨B,bt,bs.trans sl,bd.trans (by linarith only [mul_le_mul_of_nonneg_right sr pz])⟩
  clear sl
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp [Weighted.mass]⟩
  | @insert X L nx ih =>
    obtain ⟨B,bt,bs,bd⟩ := ih (fun U hu => ok U (mem_insert_of_mem hu))
    rw [card_insert_of_notMem nx,biUnion_insert,id]
    push_cast
    rcases (ok X (mem_insert_self ..)).2 with light | ⟨a,at',sub⟩
    · refine ⟨B,bt,by omega,?_⟩
      rw [union_sdiff_distrib]
      exact (nn.join ..).trans ((add_le_add ((nn.mono sdiff_subset).trans light) bd).trans_eq
        (by ring))
    · refine ⟨insert a B,insert_subset at' bt,(card_insert_le ..).trans (by omega),?_⟩
      have omitted : (X ∪ L.biUnion id) \ shadow G T (insert a B) ⊆ L.biUnion id \ shadow G T B := by
        intro x hx
        obtain ⟨mem,out⟩ := mem_sdiff.mp hx
        refine mem_sdiff.mpr ⟨(mem_union.mp mem).resolve_left ?_,fun h =>
          out (shadow_mono _ le_rfl (subset_insert a B) h)⟩
        intro hx
        obtain ⟨xt,ax⟩ := mem_nbr.mp (sub hx)
        exact out (mem_shadow.mpr ⟨xt,a,mem_insert_self ..,ax⟩)
      exact (nn.mono omitted).trans (bd.trans (by linarith))

def pool (T : Finset α) :=
  ((choices T 1) ×ˢ (choices T 10)).filter fun t => t.1 ⊆ t.2

def missed (G : SimpleGraph α) (T A : Finset α) (t : Finset α × Finset α) :=
  (A \ t.1) \ shadow G T t.2

lemma has_stars (nn : NN w) (pz : 0 ≤ z) (entry : Entry G w T q z A) :
    ∃ t ∈ pool T, Weighted.mass w (missed G T A t) ≤ 19*z := by
  obtain ⟨X,Z,small,root,rfl⟩ := entry
  rcases root with rfl | ⟨a,at',S,pack,rfl⟩
  · refine ⟨(∅,∅),by simp [pool],?_⟩
    simp only [missed,empty_union,sdiff_empty]
    exact (nn.mono (sdiff_subset.trans inter_subset_left)).trans (small.trans (by linarith))
  obtain ⟨B,bt,bs,bd⟩ := nine_stars nn pz pack
  refine ⟨({a},insert a B),mem_filter.mpr ⟨mem_product.mpr ⟨mem_choices.mpr
    ⟨singleton_subset_iff.mpr at',by simp⟩,mem_choices.mpr
      ⟨insert_subset at' bt,(card_insert_le ..).trans (by omega)⟩⟩,
    singleton_subset_iff.mpr (mem_insert_self ..)⟩,?_⟩
  apply le_trans _ (show Weighted.mass w (S \ shadow G T B) + Weighted.mass w Z ≤ 19*z by linarith)
  apply nn.cover
  intro x hx
  obtain ⟨h,out⟩ := mem_sdiff.mp hx
  obtain ⟨mem,ne⟩ := mem_sdiff.mp h
  rcases mem_union.mp (mem_inter.mp mem).1 with r | z
  · rcases mem_union.mp r with n | xs
    · obtain ⟨xt,ax⟩ := mem_nbr.mp ((mem_union.mp n).resolve_left ne)
      exact (out (mem_shadow.mpr ⟨xt,a,mem_insert_self ..,ax⟩)).elim
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨xs,fun e =>
        out (shadow_mono _ le_rfl (subset_insert a B) e)⟩))
  · exact mem_union.mpr (.inr z)

def listed (G : SimpleGraph α) (w : α → ℝ) (T : Finset α) (q : ℝ) (R : Finset α) :=
  R ∪ (High.cold G w T q \ shadow G T R)

lemma listed_sparse (nn : NN w) (pq : 0 < q) (rt : R ⊆ T) (small : R.card ≤ 1) :
    listed G w T q R ⊆ T ∧ Sparse G w (listed G w T q R) q := by
  have ct : High.cold G w T q ⊆ T := sdiff_subset
  refine ⟨union_subset rt (sdiff_subset.trans ct),?_⟩
  intro x hx
  rcases mem_union.mp hx with xr | low
  · have emp : nbr G (listed G w T q R) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨h,xy⟩ := mem_nbr.mp hy
      rcases mem_union.mp h with yr | ylo
      · exact xy.ne (card_le_one.mp small x xr y yr)
      · exact (mem_sdiff.mp ylo).2 (mem_shadow.mpr ⟨ct (mem_sdiff.mp ylo).1,x,xr,xy⟩)
    rw [deg,emp,Weighted.mass,sum_empty]
    exact pq.le
  · obtain ⟨xc,out⟩ := mem_sdiff.mp low
    apply le_trans _ (High.cold_sparse nn G T q x xc)
    apply nn.mono
    intro y hy
    obtain ⟨h,xy⟩ := mem_nbr.mp hy
    have hc := (mem_union.mp h).resolve_left fun yr => out (mem_shadow.mpr ⟨ct xc,y,yr,xy.symm⟩)
    exact mem_nbr.mpr ⟨(mem_sdiff.mp hc).1,xy⟩

variable [StabGen.Labels α]

def select (G : SimpleGraph α) (w : α → ℝ) (T A : Finset α) :=
  minimize (pool T) (fun t => Weighted.mass w (missed G T A t)) (∅,∅)

theorem rooted (nn : NN w) (pq : 0 < q) (pz : 0 ≤ z) (entry : Entry G w T q z A) :
    let t := select G w T A
    let L := listed G w T q t.1
    let E := missed G T A t
    L ⊆ T ∧ Sparse G w L q ∧ t.2 ⊆ T ∧ t.2.card ≤ 10 ∧ Weighted.mass w E ≤ 19*z ∧
    ∀ x ∈ T, (x ∈ hot G w T q → x ∈ A) → x ∉ E → x ∉ shadow G T t.2 → x ∈ L := by
  intro t L E
  obtain ⟨s,hs,sz⟩ := has_stars nn pz entry
  obtain ⟨m,le⟩ := minimize_spec (fun t => Weighted.mass w (missed G T A t)) (∅,∅) ⟨s,hs⟩
  have tp : t ∈ pool T := m
  obtain ⟨prod,sub⟩ := mem_filter.mp tp
  obtain ⟨r,d⟩ := mem_product.mp prod
  obtain ⟨rt,small⟩ := mem_choices.mp r
  obtain ⟨dt,count⟩ := mem_choices.mp d
  obtain ⟨lt,sp⟩ := listed_sparse (G:=G) nn pq rt small
  refine ⟨lt,sp,dt,count,(le s hs).trans sz,?_⟩
  intro x xt surv out sh
  apply mem_union.mpr
  by_cases xr : x ∈ t.1
  · exact .inl xr
  have cold : x ∈ High.cold G w T q :=
    mem_sdiff.mpr ⟨xt,fun hot => out (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨surv hot,xr⟩,sh⟩)⟩
  exact .inr (mem_sdiff.mpr ⟨cold,fun bad => sh (shadow_mono G le_rfl sub bad)⟩)

end Lemmata.PerfectComm.Paper.Index
