module

public import Lemmata.PerfectComm.Separator.Deterministic

/-! Take independent samples of whole pairs; the two shores need not be independent. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast
open Classical
variable {V A Ω : Type} {G : SimpleGraph V} [Finite V] [Fintype Ω] [Fintype A]
    (μ : Law Ω) (q : Ω → Input G)

def hit (q : Ω → Input G) (F : Set (Set V)) := {w | ∃ C ∈ F, Sep (q w) C}

def Light (μ : Law Ω) (q : Ω → Input G) :=
  ∀ C, μ.pr {w | Sep (q w) C} ≤ eta (Nat.card V)

omit [Finite V] in
lemma Light.dual (h : Light μ q) : Light μ (fun w => (q w).dual) :=
  fun C => (μ.mono (fun _ hw => Sep.of_dual hw)).trans (h Cᶜ)

lemma hit_le (h : Light μ q) (F : Set (Set V)) :
    μ.pr (hit q F) ≤ F.ncard * eta (Nat.card V) := by
  have sub : hit q F ⊆ ⋃ C ∈ F, {w | Sep (q w) C} :=
    fun _ ⟨C,hC,e⟩ => Set.mem_iUnion₂.mpr ⟨C,hC,e⟩
  exact (μ.mono sub).trans (μ.union_cap F _ (fun C _ => h C))

lemma first_bad (hn : 2^20 ≤ Nat.card V) (size : Nat.card A = (Nat.card V)^4)
    (h : Light μ q) : (μ.iid A).pr {w | Nat.card A < 3*(fail (q ∘ w)).ncard} ≤ 3*(117/400) := by
  have pos : 0 < Nat.card A := size.symm ▸ Nat.pow_pos (by omega)
  refine (μ.iid A).markov (fun i => {w | i ∈ fail (q ∘ w)}) pos ?_
  intro i
  let U := fun w : A → Ω => hit q (early G (tests G (others (q ∘ w) i)))
  refine μ.single i U (by norm_num) (fun w => (hit_le μ q h _).trans ?_) ?_
  · apply first_size hn
    have hl : (others (q ∘ w) i).ncard ≤ (Nat.card V)^4 :=
      (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_le_card _).trans_eq size)
    exact early_size rfl hn hl
  · intro w x
    have eq : others (q ∘ Function.update w i x) i = others (q ∘ w) i := by
      refine Set.image_congr ?_
      intro j hj
      simp only [Function.comp_apply, Function.update_of_ne (show j ≠ i from hj)]
    unfold U; rw [eq]

lemma second_bad (hn : 2^20 ≤ Nat.card V) (size : Nat.card A = (Nat.card V)^4)
    (h : Light μ q) (L : Ω → Set V) :
    (μ.iid A).pr {w | ¬ SparseLoss (q ∘ w) (L ∘ w) (budget (Nat.card V))} ≤ 1/1000 := by
  let n := Nat.card V
  let U := fun (J : Set A) (w : A → Ω) => hit q (late G (L ∘ w) J)
  have cap (J : Set A) (sz : J.ncard ≤ n^2/2) (w : A → Ω) : μ.pr (U J w) ≤ rate n ^ 2 :=
    (hit_le μ q h _).trans (second_size hn (late_size rfl hn _ sz))
  have free (J : Set A) (i : A) (hi : i ∉ J) (w : A → Ω) (x : Ω) : U J (Function.update w i x) = U J w := by
    apply congrArg (hit q)
    apply late_eq
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [Function.update_of_ne ne]
  have prob := μ.choose_after (by unfold rate; positivity) (rate_le hn) (budget n) (n^2/2) U cap free
  rw [size] at prob
  refine le_trans ((μ.iid A).mono ?_) (prob.trans (tail_bound hn))
  intro w hw
  by_contra no
  exact hw (fun J sz => le_of_not_gt (fun many => no ⟨J,sz,many⟩))

lemma not_light {I : Type} [Fintype I] (ext : ExtensionPrinciple) (perf : Perfect G)
    (hn : 2^20 ≤ Nat.card V) (size : Nat.card I = (Nat.card V)^4) (h : Light μ q) : False := by
  let D := {w : I → Ω | Nat.card I < 3*(fail (q ∘ w)).ncard}
  let E := {w : I → Ω | ¬ SparseLoss (q ∘ w) (fun i => label (q (w i))) (budget (Nat.card V))}
  let F := {w : I → Ω | ¬ SparseLoss (fun i => (q (w i)).dual) (fun i => (label (q (w i)))ᶜ) (budget (Nat.card V))}
  have a : (μ.iid I).pr D ≤ 3*(117/400) := first_bad μ q hn size h
  have b : (μ.iid I).pr E ≤ 1/1000 := second_bad μ q hn size h (fun i => label (q i))
  have c : (μ.iid I).pr F ≤ 1/1000 := second_bad μ _ hn size (Light.dual μ q h) (fun i => (label (q i))ᶜ)
  have bound : (μ.iid I).pr (D ∪ (E ∪ F)) < 1 := by
    linarith [(μ.iid I).union D (E ∪ F),(μ.iid I).union E F]
  obtain ⟨w,ok⟩ := (μ.iid I).exists_out bound
  exact deterministic ext perf hn size (q ∘ w) (le_of_not_gt (fun bad => ok (.inl bad)))
    (by_contra (fun bad => ok (.inr (.inl bad)))) (by_contra (fun bad => ok (.inr (.inr bad))))

theorem large_mass (ext : ExtensionPrinciple) (perf : Perfect G) (hn : 2^20 ≤ Nat.card V) :
    ∃ C, eta (Nat.card V) < μ.pr {w | Sep (q w) C} := by
  by_contra! h
  exact not_light μ q ext perf hn (Nat.card_fin _) h

end Lemmata.PerfectComm.Separator.Fast
