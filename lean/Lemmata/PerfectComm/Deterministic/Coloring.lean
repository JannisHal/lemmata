module

public import Lemmata.PerfectComm.Deterministic.Hit

@[expose] public section

/-! Recover an exact multicoloring by repeatedly hitting saturated cliques.
Only cliques of size at most the current color bound are enumerated.
All choices use the fixed order on the supplied vertex labels. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Paint
open Finset Classical Lemmata.PerfectComm Hit

variable {α : Type} [Fintype α] {G : SimpleGraph α}
  {d : α → ℕ} {m : ℕ} {A K T : Finset α}

def live (d : α → ℕ) := univ.filter fun v => 0 < d v

def tight (G : SimpleGraph α) (m : ℕ) (d : α → ℕ) :=
  (rows G (live d) m).filter fun K => ∑ x ∈ K, d x = m

theorem width (h : Load G d m) : Width G (live d) m := by
  intro K sub cl
  have sm := sum_le_sum (s:=K) (f:=fun _ => 1) (g:=d) (fun x hx =>
    (show 1 ≤ d x from (mem_filter.mp (sub hx)).2))
  simpa using sm.trans (h K cl)

theorem tight_mem : K ∈ tight G m d ↔
    (K ⊆ live d ∧ K.card ≤ m) ∧ G.IsClique (K : Set α) ∧ ∑ x ∈ K, d x = m := by
  simp only [tight,rows,mem_filter,mem_choices,and_assoc]

theorem exists_color (pg : Perfect G) (h : Load G d (m+1)) :
    ∃ T, Answer G (tight G (m+1) d) (live d) T := by
  apply one_color (pg.weighted h) (e:=0)
  · exact fun _ hk => (tight_mem.mp hk).2.1
  · intro K hk
    exact le_of_eq (by rw [(tight_mem.mp hk).2.2,add_zero])
  · simp
  · intro x hn
    simp [live] at hn
    exact hn

def residual (d : α → ℕ) (T : Finset α) (x : α) := d x - bit (x ∈ T)

theorem restore (sub : T ⊆ live d) (x : α) : residual d T x + bit (x ∈ T) = d x := by
  apply Nat.sub_add_cancel
  unfold bit
  split
  next hx => exact (mem_filter.mp (sub hx)).2
  next => exact Nat.zero_le _

theorem decrease (h : Load G d (m+1)) (ok : Answer G (tight G (m+1) d) (live d) T) :
    Load G (residual d T) m := by
  intro K cl
  have eq : (∑ x ∈ K, residual d T x) + (K ∩ T).card = ∑ x ∈ K, d x := by
    rw [← num_inter,num,← sum_add_distrib]
    exact sum_congr rfl fun x _ => restore ok.1 x
  have bound := h K cl
  by_cases full : ∑ x ∈ K, d x = m+1
  · have cl' : G.IsClique ((K ∩ live d : Finset α) : Set α) :=
      fun _ hx _ hy ne => cl (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
    have load : ∑ x ∈ K ∩ live d, d x = m+1 := by
      refine Eq.trans (sum_subset inter_subset_left ?_) full
      intro x hx out
      by_contra xne
      exact out (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero xne⟩⟩)
    obtain ⟨x,hx⟩ := ok.2.2 _ (tight_mem.mpr ⟨⟨inter_subset_right,
      width h _ inter_subset_right cl'⟩,cl',load⟩)
    have pos : 0 < (K ∩ T).card := card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩⟩
    omega
  · omega

variable [Labels α]

def lastColor (G : SimpleGraph α) (b : ℕ) (d : α → ℕ) : Finset α :=
  shrink G (tight G b d) b (Fintype.card α) (live d)

def paint (G : SimpleGraph α) : ℕ → (α → ℕ) → ℕ → Finset α
  | 0,_ => fun _ => ∅
  | m+1,d =>
    let T := lastColor G (m+1) d
    let P := paint G m (residual d T)
    fun i => if i = m then T else P i

theorem exact_paint (pg : Perfect G) (h : Load G d m) :
    (∀ i ∈ range m, G.IsIndepSet (paint G m d i : Set α)) ∧
    ∀ x, d x = ∑ i ∈ range m, bit (x ∈ paint G m d i) := by
  induction m generalizing d with
  | zero =>
    refine ⟨by simp,fun x => ?_⟩
    have one : G.IsClique (({x} : Finset α) : Set α) := by
      intro a ha b hb ne
      exact False.elim (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm))
    simpa using h {x} one
  | succ m ih =>
    let T := lastColor G (m+1) d
    have ok : Answer G (tight G (m+1) d) (live d) T :=
      shrink_ok pg (width h) (fun _ hk => (tight_mem.mp hk).2.1)
        (exists_color pg h) (card_le_univ _)
    obtain ⟨st,cnt⟩ := ih (decrease h ok)
    have prev (i) (hi : i ∈ range m) : paint G (m+1) d i = paint G m (residual d T) i := by
      simp only [paint,ite_eq_right (mem_range.mp hi).ne,T]
    have last : paint G (m+1) d m = T := by simp [paint,T]
    constructor
    · intro i hi
      rw [range_add_one] at hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [last]; exact ok.2.1
      · rw [prev i hi]; exact st i hi
    · intro x
      rw [sum_range_succ,last, sum_congr (s₂ := range m) (g:=fun i => bit (x ∈ paint G m (residual d T) i))
        rfl (fun i hi => by rw [prev i hi]),← cnt]
      exact (restore ok.1 x).symm

def assigned (G : SimpleGraph α) (m : ℕ) (d : α → ℕ) (x : α) : Finset ℕ :=
  (range m).filter fun i => x ∈ paint G m d i

theorem assigned_card (pg : Perfect G) (h : Load G d m) (x : α) :
    (assigned G m d x).card = d x := by
  have eq := (exact_paint pg h).2 x
  have cv (i : ℕ) : bit (x ∈ paint G m d i) = if x ∈ paint G m d i then 1 else 0 := by
    by_cases h : x ∈ paint G m d i <;> simp [bit,h]
  simp_rw [cv] at eq
  rw [sum_boole,Nat.cast_id] at eq
  exact eq.symm

theorem assigned_stable (pg : Perfect G) (h : Load G d m) {i : ℕ} (hi : i < m) :
    Gᶜ.IsClique ((univ.filter fun v => i ∈ assigned G m d v : Finset α) : Set α) := by
  intro x hx y hy ne
  exact (G.compl_adj ..).mpr ⟨ne,(exact_paint pg h).1 i (mem_range.mpr hi)
    (mem_filter.mp (mem_filter.mp hx).2).2 (mem_filter.mp (mem_filter.mp hy).2).2 ne⟩

end Lemmata.PerfectComm.StabGen.Paint
