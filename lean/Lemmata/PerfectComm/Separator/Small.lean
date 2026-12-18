module

public import Lemmata.PerfectComm.Separator.Distribution
public import Mathlib.Data.Nat.Log

/-! A dyadic form of the halving argument, valid on arbitrary graphs. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V Ω : Type} {G : SimpleGraph V}

def SeparatorOf (G : SimpleGraph V) (F : Set (Set V)) :=
  ∀ p : Input G, ∃ C ∈ F, Sep p C

namespace Fast

def LocalSep (p : Input G) (W C : Set V) :=
  p.K ∩ W ⊆ C ∧ ∀ x ∈ p.S ∩ W, x ∉ C

variable [Finite V]

lemma halve (G : SimpleGraph V) (k : ℕ) (W : Set V) (sz : W.ncard < 2^k) :
    ∃ F : Set (Set V), F.ncard ≤ 2^(k*(k+1)/2) ∧ ∀ p : Input G, ∃ C ∈ F, LocalSep p W C := by
  induction k generalizing W with
  | zero =>
    rw [pow_zero] at sz
    rw [(Set.ncard_eq_zero W.toFinite).mp (by omega)]
    exact ⟨{∅},by simp,by simp [LocalSep]⟩
  | succ k ih =>
    let high := {v | 2^k ≤ (W ∩ O G v).ncard}
    let T := fun v => if v ∈ high then W \ O G v else W ∩ O G v
    rw [pow_succ] at sz
    have bound (v) : (T v).ncard < 2^k := by
      unfold T; split
      · rename_i h
        change 2^k ≤ (W ∩ O G v).ncard at h
        have e := Set.ncard_inter_add_ncard_sdiff_eq_ncard W (O G v)
        omega
      · exact lt_of_not_ge (by assumption)
    choose F card cov using fun v => ih (T v) (bound v)
    let lift := fun v C => if v ∈ high then O G v ∪ (C : Set V) else insert v (C ∩ O G v)
    let cuts := ⋃ v ∈ W, lift v '' F v
    refine ⟨insert high cuts,?_,?_⟩
    · have h : cuts.ncard ≤ W.ncard * 2^(k*(k+1)/2) :=
        ncard_biUnion _ _ _ (fun v _ => ncard_image _ (card v))
      have eq : (k+1)*(k+1+1)/2 = (k+1) + k*(k+1)/2 := by
        rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]; omega
      rw [eq,pow_add,pow_succ]
      have b := Nat.mul_le_mul_right (2^(k*(k+1)/2)) sz
      have : 0 < 2^(k*(k+1)/2) := by positivity
      nlinarith [Set.ncard_insert_le high cuts]
    · intro p
      by_cases low : ∃ v ∈ p.K ∩ W, v ∉ high
      · obtain ⟨v,hv,lo⟩ := low
        obtain ⟨C,hC,yes,no⟩ := cov v p
        refine ⟨lift v C,Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨v,hv.2,C,hC,rfl⟩),?_⟩
        simp only [lift,T,lo,ite_false] at yes no ⊢
        constructor
        · intro x hx
          by_cases eq : x = v
          · exact .inl eq
          have adj := p.clique hv.1 hx.1 (Ne.symm eq)
          exact .inr ⟨yes ⟨hx.1,hx.2,adj⟩,adj⟩
        · rintro x hx (rfl|⟨hc,adj⟩)
          · exact p.disj hv.1 hx.1
          · exact no x ⟨hx.1,hx.2,adj⟩ hc
      by_cases big : ∃ v ∈ p.S ∩ W, v ∈ high
      · obtain ⟨v,hv,hi⟩ := big
        obtain ⟨C,hC,yes,no⟩ := cov v p
        refine ⟨lift v C,Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨v,hv.2,C,hC,rfl⟩),?_⟩
        simp only [lift,T,hi,ite_true] at yes no ⊢
        constructor
        · exact fun _ hx => or_iff_not_imp_left.mpr (fun out => yes ⟨hx.1,hx.2,out⟩)
        · intro x hx
          have miss := p.stable hv.1 hx.1
          exact fun e => no x ⟨hx.1,hx.2,miss⟩ (e.resolve_left miss)
      exact ⟨high,Set.mem_insert _ _,fun x hx => by_contra (fun out => low ⟨x,hx,out⟩),
        fun x hx h => big ⟨x,hx,h⟩⟩

lemma dyadic (G : SimpleGraph V) (hn : 2 ≤ Nat.card V) (small : Nat.card V < 2^20) :
    ∃ F, 2*F.ncard ≤ Nat.card V^12 ∧ SeparatorOf G F := by
  let l := Nat.log 2 (Nat.card V)
  have low : 1 ≤ l := Nat.log_pos (by decide) hn
  have hi : l < 20 := Nat.log_lt_of_lt_pow (by omega) small
  have exp : 1+(l+1)*(l+1+1)/2 ≤ l*12 := by
    have h : (l+1)*(l+1+1) = l*l+3*l+2 := by ring
    have le : l*l+19 ≤ 20*l := by nlinarith
    omega
  obtain ⟨F,bd,cov⟩ := halve G (l+1) Set.univ (by rw [Set.ncard_univ]; exact Nat.lt_pow_succ_log_self (by decide) _)
  refine ⟨F,(Nat.mul_le_mul_left 2 bd).trans ?_,?_⟩
  · have u := Nat.pow_le_pow_right (n:=2) (by decide) exp
    rw [pow_add,pow_one,pow_mul] at u
    exact u.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _)
  · intro p
    obtain ⟨C,hc,y,n⟩ := cov p
    exact ⟨C,hc,fun _ e => y ⟨e,Set.mem_univ _⟩,fun x e => n x ⟨e,Set.mem_univ _⟩⟩

theorem mass [Fintype Ω] (ext : ExtensionPrinciple) (perf : Perfect G) (hn : 2 ≤ Nat.card V)
    (μ : Law Ω) (q : Ω → Input G) : ∃ C, eta (Nat.card V) < μ.pr {w | Sep (q w) C} := by
  rcases le_or_gt (2^20) (Nat.card V) with big|small
  · exact large_mass μ q ext perf big
  obtain ⟨F,bd,cov⟩ := dyadic G hn small
  by_contra! h
  have sub : Set.univ ⊆ hit q F := fun w _ => cov (q w)
  have le := (μ.mono sub).trans (hit_le μ q h F)
  rw [μ.all,eta] at le
  have pos : 0 < (Nat.card V:ℝ) := by exact_mod_cast (show 0 < Nat.card V by omega)
  have size : 2*(F.ncard:ℝ) ≤ (Nat.card V:ℝ)^12 := by exact_mod_cast bd
  field_simp at le
  linarith [pow_pos pos 12]

end Fast
end Lemmata.PerfectComm.Separator
