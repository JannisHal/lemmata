module

public import Lemmata.PerfectComm.Paper.Combine
public import Lemmata.PerfectComm.Paper.Index

@[expose] public section

/-! Send one index per listed set. Later deletions do not change the
starting weights or the other sets of the preliminary logbook. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Merge
open Finset Classical
open StabGen (Tree Checked Labels)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
open Lemmata.PerfectComm (Perfect)
variable {α : Type} [Fintype α] [StabGen.Labels α] {G : SimpleGraph α}
  {U V Y : Finset α} {w : α → ℝ} {e k : ℕ} {l s : Logbook α}

def sparsify (G : SimpleGraph α) (w : α → ℝ) (W : ℝ) (e k : ℕ) :
    Logbook α → Finset α → Tree α (Logbook α)
  | [],U => .done U []
  | (f,T)::L,U =>
    let F := color G f
    let C := StabGen.High.cold F w T (W/2^e)
    (Index.query F f U T w W e (k+2)).bind fun Z _ =>
      (sparsify G w W e k L Z).bind fun X r => .done X ((f,C)::r)

structure Thinned (G : SimpleGraph α) (w : α → ℝ) (W : ℝ) (e k : ℕ) (l : Logbook α)
    (U : Finset α) (s : Logbook α) : Prop where
  len : ∀ g, slots g s = slots g l
  log : Logged G w (W/2^e) s
  lost : ∃ E, Weighted.mass w E ≤ l.length * (12 * (W / 2^k)) ∧
    ∀ x ∈ U, x ∉ E → freq l x ≤ freq s x

lemma sparsify_ok (pg : Perfect G) (nn : NN w) (pw : 0 < Weighted.mass w V) (deep : k ≤ e)
    (log : Logged G w (Weighted.mass w V / 2^k) l)
    (inside : ∀ f T, (f,T) ∈ l → T ⊆ V) (U : Finset α) :
    Checked G U (l.length * H e (k+2)) (sparsify G w (Weighted.mass w V) e k l U)
      (Thinned G w (Weighted.mass w V) e k l) := by
  induction l generalizing U with
  | nil =>
    rw [sparsify]
    exact .done ⟨fun _ => rfl,by simp [Logged],∅,by simp [Weighted.mass],fun _ _ _ => le_rfl⟩
  | cons i l ih =>
    obtain ⟨f,T⟩ := i
    have tv := inside f T (by simp)
    have sp := log f T (by simp)
    have sm : Weighted.mass w V / 2^e ≤ Weighted.mass w V / 2^k := div_le_div_of_nonneg_left pw.le
      (by positivity) (pow_le_pow_right₀ (by norm_num) deep)
    have prec : 2*(Weighted.mass w V/2^(k+2)) ≤ Weighted.mass w V / 2^k := by
      rw [pow_add]
      field_simp
      linarith
    rw [sparsify,List.length_cons,Nat.succ_mul,add_comm]
    apply (Index.query_mass pg nn pw (nn.mono tv) sp (by omega : 1 ≤ k+2) sm prec U).bind
    intro Z _ B ans
    apply (ih log.tail (fun g S hs => inside g S (List.mem_cons.mpr (.inr hs))) Z).thenDo
      (n:=0) le_rfl
    intro X xz r out
    apply Checked.done
    refine ⟨fun g => by rw [slots,slots,out.len],out.log.cons (StabGen.High.cold_sparse nn _ _ _),?_⟩
    obtain ⟨E,em,keep⟩ := out.lost
    refine ⟨B ∪ E,?_,?_⟩
    · rw [List.length_cons]
      push_cast
      exact (nn.join ..).trans ((add_le_add ans.1 em).trans_eq (by ring))
    · intro x xx avoid
      obtain ⟨xb,xe⟩ := notMem_union.mp avoid
      have low : x ∉ hot (color G f) w T (Weighted.mass w V/2^e) := fun h =>
        xb (ans.2 x (xz xx) h)
      have gr := keep x xx xe
      rw [freq_add,freq_add]
      simp only [StabGen.High.cold,mem_sdiff,low,not_false_eq_true,and_true]
      omega

end Lemmata.PerfectComm.Paper.Merge
