module

public import Lemmata.RLModelMismatch.Proof.ExactTrace

@[expose] public section

namespace Lemmata.RLModelMismatch.ExactTrace
open Lemmata.RL Filter
open scoped Topology
noncomputable section

/-- A shifted harmonic clock with even numerator and odd denominator. -/
def a (n : ℕ) : ℝ := 2/(2*n+3 : ℝ)

theorem steps : RobbinsMonro a ∧ ∀ n, 0 < a n ∧ a n ≤ 1 := by
  have hl (n : ℕ) : 1/(n+1 : ℝ)/2 ≤ a n := by unfold a; field_simp; linarith
  have hu (n : ℕ) : a n ≤ 1/(n+1 : ℝ) := by unfold a; field_simp; linarith
  have hp (n) : 0 < a n := by unfold a; positivity
  refine ⟨⟨fun n => (hp n).le,?_,?_⟩,fun n => ⟨hp n,(hu n).trans (by rw [div_le_iff₀ (by positivity)]; simp)⟩⟩
  · apply tendsto_atTop_mono _ (RobbinsMonro.harmonic.div (by norm_num : (0:ℝ) < 2)).divergent
    exact fun _ => Finset.sum_le_sum fun i _ => hl i
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => pow_le_pow_left₀ (hp i).le (hu i) _)
      RobbinsMonro.harmonic.square

def trajectory (l : ℝ) (hl : 0 ≤ l) (restart : Bool) (n : ℕ) : Table :=
  (R.geometric restart hl).run C a 0 (fun _ _ => ()) n ()

def run (restart : Bool) := trajectory r (by norm_num [r]) restart

theorem update (restart : Bool) (n : ℕ) (i : Fin 3) :
    run restart (n+1) i = run restart n i + a n * g (run restart n) i := by
  rw [← increment restart]; rfl

/-- A coordinate transverse to the contracting line near the Bellman solution. -/
def y (x : Table) := 5*x 0-4*x 1-x 2-5

private def OddDen (x : ℝ) : Prop := ∃ m n : ℤ, Odd n ∧ n*x = (m:ℝ)

private lemma nat (m : ℕ) : OddDen m := ⟨m,1,by norm_num,by simp⟩

private lemma add {x y : ℝ} (hx : OddDen x) (hy : OddDen y) : OddDen (x+y) := by
  obtain ⟨m,n,hn,hx⟩ := hx
  obtain ⟨p,q,hq,hy⟩ := hy
  refine ⟨q*m+n*p,n*q,hn.mul hq,?_⟩
  push_cast; rw [← hx,← hy]; ring

private lemma sub {x y : ℝ} (hx : OddDen x) (hy : OddDen y) : OddDen (x-y) := by
  obtain ⟨m,n,hn,hx⟩ := hx
  obtain ⟨p,q,hq,hy⟩ := hy
  refine ⟨q*m-n*p,n*q,hn.mul hq,?_⟩
  push_cast; rw [← hx,← hy]; ring

private lemma mul {x y : ℝ} (hx : OddDen x) (hy : OddDen y) : OddDen (x*y) := by
  obtain ⟨m,n,hn,hx⟩ := hx
  obtain ⟨p,q,hq,hy⟩ := hy
  refine ⟨m*p,n*q,hn.mul hq,?_⟩
  push_cast; rw [← hx,← hy]; ring

private lemma scaled (restart : Bool) (n : ℕ) : ∀ i, OddDen (run restart n i / 2) := by
  have h₀ : OddDen 0 := by simpa using nat 0
  have h₁ : OddDen 1 := by simpa using nat 1
  have h₂ : OddDen 2 := by simpa using nat 2
  induction n with
  | zero => intro i; change OddDen (0/2); simpa using h₀
  | succ n ih =>
    let x := run restart n
    have hx (i) : OddDen (x i) := by convert mul h₂ (ih i) using 1; unfold x; ring
    have he (i) : OddDen (δ x i) := by
      refine sub (add ?_ (mul ⟨90,91,⟨45,by norm_num⟩,by norm_num⟩ ?_)) (hx i)
      · unfold point; split <;> assumption
      · rw [max_def]; split <;> apply hx
    have hd : OddDen d := ⟨54,55,⟨27,by norm_num⟩,by norm_num [d]⟩
    have hg (i) : OddDen (g x i) := by
      unfold g; split
      · exact add (he 0) (mul hd (add (he 1) (mul hd (he 2))))
      · split
        · exact add (he 1) (mul hd (he 2))
        · exact he 2
    have ha : OddDen (a n/2) := by
      refine ⟨1,2*(n:ℤ)+3,⟨n+1,by ring⟩,?_⟩
      unfold a; push_cast; field_simp
    intro i
    rw [update,add_div,mul_div_right_comm]
    exact add (ih i) (mul ha (hg i))

/-- No finite prefix lands on the exceptional line, including prefixes in which
nature changes its maximizing row. -/
theorem transverse (restart : Bool) (n : ℕ) : y (run restart n) ≠ 0 := by
  have hi := scaled restart n
  have hh := sub (sub (mul (nat 5) (hi 0)) (mul (nat 4) (hi 1))) (hi 2)
  norm_num at hh
  intro he
  unfold y at he
  have h : OddDen (5/2) := by convert hh using 1; linarith
  obtain ⟨m,n,⟨k,hk⟩,he⟩ := h
  have hz : n*5 = m*2 := by
    have : (n:ℝ)*5 = m*2 := by linarith
    exact_mod_cast this
  omega

end
end Lemmata.RLModelMismatch.ExactTrace
