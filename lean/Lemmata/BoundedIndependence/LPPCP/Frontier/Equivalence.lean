module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Local
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The affine-feature characterization at the family level. Polynomial
budgets are actual natural-coefficient polynomials; the degree and margin
are chosen once, before the dimension. The two switches are independent:
`fixed` fixes the host, `scalar` restricts the multiplier. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

namespace LPPCP.Frontier
open Polynomial (C)

lemma budget_poly (B : Polynomial ℕ) (t K h r : ℕ) :
    ∃ B' : Polynomial ℕ, ∀ n, B'.eval n = budget (B.eval n) t K h r := by
  let k := C 24*(B+1)
  let M := C 256*(B+1)
  let x := B+M*(k+1)
  let T := (C 2*(x+(M+M)*(x+1)+x))^t+1
  let v := B+(M+B*(T+T*C K))
  refine ⟨v+1+C 4*(C r*(B+1))*((C h+C 2)*(T*(C K+1)))+(B+(B+1)*B),fun n => ?_⟩
  simp only [v,T,x,k,M,budget,volume,tapes,length,Cover.room,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_one]

variable {X Y : ℕ → Type} (S : (n : ℕ) → X n → Y n → ℝ) (fixed scalar : Bool)

def Admits := ∃ (B : Polynomial ℕ) (q : ℕ) (g : ℝ), 0 < q ∧ 0 < g ∧
  ∀ n, LocalCosts (S n) fixed scalar q (B.eval n) g

def Verifiable := ∃ (B : Polynomial ℕ) (g : ℝ), 0 < g ∧ ∀ n, Features (S n) fixed scalar (B.eval n) g

def Compiles := ∃ (B : Polynomial ℕ) (g c : ℝ), 0 < g ∧ 0 < c ∧
  ∀ n, Unweighted (S n) fixed scalar (B.eval n) g c

lemma dictionary : Admits S fixed scalar → Verifiable S fixed scalar := by
  rintro ⟨B,q,g,hq,hg,H⟩
  obtain ⟨k,hk⟩ := necessary hq
  refine ⟨B+B*C k,g,hg,fun n => ?_⟩
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hk (H n)

lemma compile [∀ n, Nonempty (Y n)] : Verifiable S fixed scalar → Compiles S fixed scalar := by
  rintro ⟨B,g,hg,H⟩
  obtain ⟨t,K,h,r,hc⟩ := sufficient hg
  obtain ⟨B',hb⟩ := budget_poly B t K h r
  have := scale_pos h
  exact ⟨B',g/(2*scale h),2/scale h,by positivity,by positivity,fun n => by rw [hb]; exact hc (H n)⟩

lemma forget : Compiles S fixed scalar → Admits S fixed scalar := by
  rintro ⟨B,g,c,hg,_,H⟩
  refine ⟨B+B*B*B+1,3,g,by decide,hg,fun n => ?_⟩
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one] using localize (H n)

/-- Theorem 1, for general row-dependent scopes (`false`) and for a fixed
host (`true`). No approximation, analytic, coding or proximity input is
assumed. This is an existence theorem, not an algorithm for finding features. -/
theorem characterization [∀ n, Nonempty (Y n)] :
    (Admits S fixed scalar ↔ Verifiable S fixed scalar) ∧
    (Verifiable S fixed scalar ↔ Compiles S fixed scalar) :=
  ⟨⟨dictionary S fixed scalar,(forget S fixed scalar) ∘ (compile S fixed scalar)⟩,
   ⟨compile S fixed scalar,(dictionary S fixed scalar) ∘ (forget S fixed scalar)⟩⟩
end LPPCP.Frontier
