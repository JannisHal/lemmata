module

public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.TspBounds

/-! Local switch inequalities and the integer power certificate for the
weighted shortest-path construction in `Weighted.Lower`. -/
namespace TspSwitch

/-- Exterior parities at the two ends of a switch. -/
theorem parities (x y X Y : Bool) (cut : ((x ^^ y) ^^ X) ^^ Y = false) :
    (!x ^^ y) = (!X ^^ Y) := by
  revert cut
  cases x <;> cases y <;> cases X <;> cases Y <;> decide

/-- A guard is parallel to the two ports of ONE end of a leaf. It
preserves the end error, and changing the twist error costs at most one. -/
def price (a d silent : Bool) : ℕ :=
  (a || d).toNat + (a && silent).toNat

theorem absorb (a d left right guard : Bool) :
    price a (d ^^ guard) (!left && !(right ^^ guard)) ≤
      price a d (!left && !right) + guard.toNat := by
  cases a <;> cases d <;> cases left <;> cases right <;> cases guard <;> decide

theorem leaf_flip (x y X t g : Bool) :
    (x ^^ y) = ((x ^^ g) ^^ (y ^^ g)) ∧
    ((t ^^ X) ^^ (x ^^ g)) = (((t ^^ X) ^^ x) ^^ g) := by
  cases x <;> cases y <;> cases X <;> cases t <;> cases g <;> decide

/-- Only use this when each port has one exterior edge. Here the four
entries are EDGE multiplicities. At a triangle port two distinct edges
may instead account for a total of two. -/
theorem one_doubled_edge (a b c d : ℕ) (h : 2*a + 2*b + 2*c + 2*d = 2) :
    (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=0 ∧ b=1 ∧ c=0 ∧ d=0) ∨
    (a=0 ∧ b=0 ∧ c=1 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c=0 ∧ d=1) := by omega

/-- Weighted six-cycle. The edges in cyclic order are a,b,u,c,d,v and
the exterior multiplicities are x,y,X,Y at vertices 0,2,3,5. We need
only the four adjacent arm pairs and the two arm cuts besides the switch and degrees. -/
def clean (x y X Y : ℕ) : Prop :=
  (x = 1 ∧ y = 0 ∧ X = 0 ∧ Y = 1) ∨ (x = 0 ∧ y = 1 ∧ X = 1 ∧ Y = 0)

lemma closed_arm (a b x y i j k e f : ℕ)
    (h0 : a + x = 2*i+2) (h1 : a + b = 2*j+2)
    (h2 : b + y = 2*k+2) (g0 : 2 ≤ b + x) (g1 : 2 ≤ a + y)
    (g : 2 ≤ x+y) (he : x = 2*e) (hf : y = 2*f) :
    6 ≤ a+b+x+y := by
  by_cases hj : j = 0
  · have hh : a = 0 ∨ b = 0 := by omega
    omega
  · omega

lemma arm_end (a b u v x y i k : ℕ)
    (h0 : v+a+x=2*i+2) (h2 : b+u+y=2*k+2)
    (g0 : 2 ≤ v+b+x) (g1 : 2 ≤ a+u+y)
    (hr : u+v=1) (hs : x+y=1) (ha : a+b=2) : x=u ∧ y=v := by
  have ab : a=1 ∧ b=1 := by omega
  omega

lemma switch_arith (left right rail ext : ℕ)
    (hl : 1 ≤ left) (hr : 1 ≤ right) (he : 2 ≤ ext)
    (hc : 4 ≤ rail+rail+ext) (parity : ∃ t, ext = 2*t) :
    73 ≤ 14*(left+right)+15*(rail+ext) ∧
    (14*(left+right)+15*(rail+ext) < 87 → ext=2 ∧ rail=1 ∧ left=1 ∧ right=1) ∧
    (∀ v, rail=2*v → 88 ≤ 14*(left+right)+15*(rail+ext)) := by
  obtain ⟨t, ht⟩ := parity
  refine ⟨by omega, by omega, ?_⟩
  intro v hv
  omega

lemma arm_sum (a b u v x y i k : ℕ) (h0 : v+a+x=2*i+2) (h2 : b+u+y=2*k+2)
    (j : ℕ) (h1 : a+b=2*j+2) : ∃ t, u+v+x+y=2*t := by
  refine ⟨i+k+1-j, ?_⟩
  omega

theorem six (a b u c d v x y X Y i j k l r s : ℕ)
    (h0 : v + a + x = 2*i+2) (h1 : a + b = 2*j+2)
    (h2 : b + u + y = 2*k+2) (h3 : u + c + X = 2*l+2)
    (h4 : c + d = 2*r+2) (h5 : d + v + Y = 2*s+2)
    (g0 : 2 ≤ v + b + x) (g1 : 2 ≤ a + u + y)
    (g3 : 2 ≤ u + d + X) (g4 : 2 ≤ c + v + Y)
    (left : 2 ≤ u+v+x+y) (right : 2 ≤ u+v+X+Y)
    (out : 2 ≤ x+y+X+Y) :
    73 ≤ 7*(a+b+c+d)+15*(u+v+x+y+X+Y) ∧
    (7*(a+b+c+d)+15*(u+v+x+y+X+Y) < 87 → clean x y X Y) ∧
    (∀ e : ℕ, x+y=2*e → 88 ≤ 7*(a+b+c+d)+15*(u+v+x+y+X+Y)) ∧
    (∀ e f g h : ℕ, x = 2*e → y = 2*f → X = 2*g → Y = 2*h →
     7*(a+b+c+d)+15*(u+v+x+y+X+Y) < 116 → x+y+X+Y = 2) := by
  obtain ⟨p,hp⟩ := arm_sum _ _ _ _ _ _ _ _ h0 h2 _ h1
  obtain ⟨q,hq⟩ := arm_sum _ _ _ _ _ _ _ _ h3 h5 _ h4
  have hq' : u+v+X+Y=2*q := by rw [add_comm u v]; exact hq
  clear hq
  have parity : ∃ t, x+y+X+Y=2*t := by
    refine ⟨p+q-(u+v), ?_⟩
    clear * - hp hq'
    omega
  have cost := switch_arith (j+1) (r+1) (u+v) (x+y+X+Y) (by omega) (by omega)
    out (by clear * - left right; omega) parity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := cost.1
    clear * - this h1 h4
    omega
  · intro cheap
    have low : 14*((j+1)+(r+1))+15*((u+v)+(x+y+X+Y))<87 := by
      clear * - cheap h1 h4
      omega
    obtain ⟨ext,rail,hj,hr⟩ := cost.2.1 low
    have hx : x+y = 1 ∧ X+Y = 1 := by
      clear * - left right rail ext
      omega
    have e1 := arm_end _ _ _ _ _ _ _ _ h0 h2 g0 g1 rail hx.1 (by rw [h1]; omega)
    have e2 := arm_end _ _ _ _ _ _ _ _ h3 h5 g3 g4 (by rw [add_comm]; exact rail)
      hx.2 (by rw [h4]; omega)
    clear * - e1 e2 rail
    unfold clean
    omega
  · intro e he
    have hr : u+v=2*(p-e) := by
      clear * - hp he
      omega
    have bound := cost.2.2 (p-e) hr
    clear * - bound h1 h4
    omega
  · intro e f g h he hf hg hh cheap
    by_contra hn
    have ht : 4 ≤ x+y+X+Y := by
      clear * - out hn he hf hg hh
      omega
    have uv : u+v ≤ 1 := by
      clear * - ht cheap h1 h4
      omega
    have zero : u = 0 ∧ v = 0 := by
      clear * - hp uv he hf
      omega
    obtain ⟨rfl,rfl⟩ := zero
    have ha := closed_arm a b x y i j k e f (by simpa using h0) h1 (by simpa using h2)
      (by simpa using g0) (by simpa using g1) (by simpa using left) he hf
    have hb := closed_arm c d X Y l r s g h (by simpa using h3) h4 (by simpa using h5)
      (by simpa using g3) (by simpa using g4) (by simpa using right) hg hh
    clear * - ha hb ht cheap
    omega


/-- For an unweighted switch with no repeat, after forcing the two arms
only the four choice edges and the middle edge remain. The last four
hypotheses exclude the doubled middle edge, the outer cycle and the two five-cycles. -/
theorem eight_clean (x y X Y a b c d bridge : ℕ)
    (l0 : x+a=1) (l2 : y+b=1) (r5 : X+c=1) (r7 : Y+d=1)
    (m3 : b+bridge+d=2) (m4 : a+bridge+c=2)
    (single : bridge ≤ 1) (out : 2 ≤ x+y+X+Y) (left : a+b+bridge ≤ 2) (right : c+d+bridge ≤ 2) :
    clean x y X Y := by
  unfold clean
  omega

/-- Sum of squares of the four possible conditional factors after
summing over the twist and the end error. -/
def fourSquares (A B D s t : ℝ) :=
  (A*s*t+B)^2 + (A*s+D*t)^2 + (A*t+D*s)^2 + (A+D*s*t)^2

theorem four_expand (A B D s t : ℝ) :
    fourSquares A B D s t =
      (A^2 + D^2)*(1+s^2)*(1+t^2) - (D^2-B^2) + 2*A*(B+3*D)*s*t := by
  unfold fourSquares
  ring

/-- A sharp two-variable estimate, with an explicit square certificate. -/
theorem majorant {A B D C s t : ℝ}
    (hpos : 0 < 2*A*(B+3*D) + (D^2-B^2))
    (hcoef : (2*A*(B+3*D))^2 ≤
      4*(2*A*(B+3*D) + (D^2-B^2))*(C^2 - A^2 - D^2)) :
    fourSquares A B D s t ≤ C^2 * (1+s^2) * (1+t^2) := by
  rw [four_expand]
  let b := 2*A*(B+3*D)
  let δ := D^2-B^2
  change 0 < b+δ at hpos
  change b^2 ≤ 4*(b+δ)*(C^2 - A^2 - D^2) at hcoef
  have bound : 4*(b+δ)*(b*s*t-δ) ≤ b^2*((1+s^2)*(1+t^2)) := by
    have certificate :
        b^2*((1+s^2)*(1+t^2)) - 4*(b+δ)*(b*s*t-δ) =
        (b*s*t-b-2*δ)^2 + (b*(s-t))^2 := by ring
    exact sub_nonneg.mp (by rw [certificate]; positivity)
  have bound' := le_trans bound (mul_le_mul_of_nonneg_right hcoef
    (by positivity : 0 ≤ (1+s^2)*(1+t^2)))
  rw [mul_assoc (4*(b+δ))] at bound'
  have final := le_of_mul_le_mul_left bound' (by positivity : 0 < 4*(b+δ))
  dsimp [b, δ] at final
  linarith only [final]

/-- At the leaves of a triangle graph B=D. -/
theorem leaf_factor (A D s t : ℝ) (ha : 0 < A) (hd : 0 < D) :
    fourSquares A D D s t ≤ (A+D)^2*(1+s^2)*(1+t^2) := by
  apply majorant
  · rw [sub_self, add_zero]
    positivity
  · apply le_of_eq
    ring

theorem metric_factor (s t : ℝ) :
    fourSquares (1+(21/26)^14) (2*(21/26)^43) (2*(21/26)^15) s t ≤
      (111183/100000:ℝ)^2*(1+s^2)*(1+t^2) :=
  majorant (by norm_num) (by norm_num)

theorem metric_leaf : 1 + (21/26:ℚ)^14 + 2*(21/26)^15 ≤ 113152/100000 := by norm_num

theorem graph_factor (s t : ℝ) :
    fourSquares (24/23) (2/529) (2/23) s t ≤ (1110237/1000000:ℝ)^2*(1+s^2)*(1+t^2) :=
  majorant (by norm_num) (by norm_num)

theorem guarded_factor (s t : ℝ) :
    fourSquares (21/20) (1/200) (1/10) s t ≤ (112703/100000:ℝ)^2*(1+s^2)*(1+t^2) :=
  majorant (by norm_num) (by norm_num)

/-- A 2 by 2 matrix carrying a leaf message or a pair of hub links.
The difference is the sum of the two squared determinants. -/
theorem contract (a b c d x y : ℝ) :
    (a*x + b*y)^2 + (c*x+d*y)^2 ≤ (a^2+b^2+c^2+d^2)*(x^2+y^2) := by
  apply sub_nonneg.mp
  have eq : (a^2+b^2+c^2+d^2)*(x^2+y^2) - ((a*x+b*y)^2 + (c*x+d*y)^2) =
      (a*y-b*x)^2 + (c*y-d*x)^2 := by ring
  rw [eq]
  positivity

set_option exponentiation.threshold 500000 in
theorem metric_power :
    (111183:ℕ)^100000 * 113152^200000 * 26^(3*161245) <
      100000^300000 * 21^(3*161245) * 2^199998 := by decide +kernel

set_option exponentiation.threshold 400000 in
theorem graph_power :
    (1110237:ℕ)^100000 * 26^200000 * 23^(3*11019) <
      1000000^100000 * 23^200000 * 2^199998 := by decide +kernel

set_option exponentiation.threshold 400000 in
theorem guarded_power :
    (112703:ℕ)^300000 * 20^(3*11433) <
      100000^300000 * 2^199998 := by decide +kernel

theorem margins :
    (1.022088:ℚ) * (73+60/6000000+480/3000000000) + 5/10^6 < 73+1.61245 ∧
    (1.013773:ℚ) * (8+2/6000000+16/3000000000) + 5/10^6 < 8+0.11019 ∧
    (1.009527:ℚ) * (12+2/6000000+16/3000000000) + 5/10^6 < 12+0.11433 ∧
    (1.005716:ℚ) * (20+2/6000000+16/3000000000) + 5/10^6 < 20+0.11433 := by norm_num

/-- The three-color convolution estimate in the proof of (2).
It applies in particular to the XOR group. Squaring removes square roots. -/
theorem three_colors {G : Type*} [Fintype G] [AddGroup G] (F : G → ℝ)
    (hF : ∀ x, 0 ≤ F x) :
    (∑ x, ∑ y, F x * (F y * F (x+y))) ^ 2 ≤
      (Fintype.card G : ℝ) * (∑ x, (F x) ^ 2) ^ 3 := by
  let S := ∑ x, (F x) ^ 2
  have shift (x : G) : (∑ y, F (x+y) ^ 2) = S :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (by intro; rfl)
  have inner (x : G) : (∑ y, F y * F (x+y)) ≤ S := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F (fun y => F (x+y))
    rw [shift x] at cs
    change (∑ y, F y * F (x+y)) ^ 2 ≤ S * S at cs
    have hS : 0 ≤ S := by unfold S; positivity
    nlinarith
  have combine : (∑ x, ∑ y, F x * (F y * F (x+y))) ≤ (∑ x, F x)*S := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (inner x) (hF x)
  have bound : (∑ x, F x)^2 ≤ (Fintype.card G : ℝ)*S := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : G => (1:ℝ)) F
    simpa [S] using cs
  have h : 0 ≤ (∑ x, ∑ y, F x * (F y * F (x+y))) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hF x) (mul_nonneg (hF y) (hF _))
  calc
    _ ≤ ((∑ x, F x)*S)^2 := pow_le_pow_left₀ h combine 2
    _ = (∑ x, F x)^2*S^2 := mul_pow _ _ _
    _ ≤ ((Fintype.card G : ℝ)*S)*S^2 := mul_le_mul_of_nonneg_right bound (sq_nonneg _)
    _ = _ := by unfold S; ring

end TspSwitch
