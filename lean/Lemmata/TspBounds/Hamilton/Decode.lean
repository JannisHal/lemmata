module

public import Lemmata.TspBounds.Hamilton.Incidence

@[expose] public section

namespace Lemmata.TspBounds

/-! Read back all canonical bits from even degrees. These identities
are independent of the way the rows are wired. -/
namespace Hamilton.Network
open Row

def decode (r : Fin 9 → Bool) (t : Fin 6 → Bool) : Seed :=
  ((r 0,r 2,r 4),(t 0,t 1,t 2),(t 3,t 4,t 5))

lemma parity_rule (a b c : Bool) : Even (a.toNat + b.toNat + c.toNat) →
    b = (a ^^ c) := by
  revert a b c
  decide +kernel

lemma decoded (r : Fin 9 → Bool) (m : Mask) (t : Fin 6 → Bool)
    (h : ∀ k, Even (localDeg r m t k)) :
    r = rail (decode r t) ∧ t = tie (decode r t) ∧ m = mask (decode r t) := by
  have e₁ : r 1 = (r 0 ^^ t 1) := parity_rule _ _ _ (by simpa [localDeg,railLoad,
    atRail,atTie,external] using (h 1))
  have e₃ : r 3 = (r 2 ^^ t 1) := parity_rule _ _ _ (by simpa [localDeg,railLoad,
    atRail,atTie,external] using (h 4))
  have e₅ : r 5 = (r 4 ^^ t 0) := parity_rule _ _ _ (by simpa [localDeg,railLoad,
    atRail,atTie,external] using (h 7))
  have e₆ : r 6 = (r 5 ^^ t 3) := parity_rule _ _ _ (by simpa [localDeg,railLoad,
    atRail,atTie,external] using (h 8))
  have e₇ : r 7 = (r 6 ^^ t 2) := parity_rule _ _ _ (by simpa [localDeg,railLoad,
    atRail,atTie,external] using (h 9))
  have e₈ : r 8 = (r 7 ^^ t 4) := parity_rule _ _ _ (by simpa [localDeg,railLoad,
    atRail,atTie,external] using (h 10))
  have rfls : r = rail (decode r t) := by
    funext j
    fin_cases j <;> simp [e₁,e₃,e₅,e₆,e₇,e₈,decode,rail,tie]
  have ties : t = tie (decode r t) := by funext j; fin_cases j <;> rfl
  have ex (k : Fin 12) (e : railLoad (fun j => (r j).toNat) k = (r (atRail k)).toNat) :
      external m k = (r (atRail k) ^^ t (atTie k)) := by
    apply parity_rule
    have := h k
    rwa [localDeg,e] at this
  refine ⟨rfls,ties,?_⟩
  have ha : m = ((r 0 ^^ t 0,r 1 ^^ t 2),(r 2 ^^ t 3,r 3 ^^ t 4),
      (r 4 ^^ t 5,r 8 ^^ t 5)) :=
    Prod.ext (Prod.ext (ex 0 rfl) (ex 2 rfl))
      (Prod.ext (Prod.ext (ex 3 rfl) (ex 5 rfl)) (Prod.ext (ex 6 rfl) (ex 11 rfl)))
  exact ha.trans (by unfold mask; rw [← rfls,← ties])

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma local_degree (u : Seed) (k : Fin 12) :
    localDeg (rail u) (mask u) (tie u) k = if hole u k then 0 else 2 := by
  revert u k
  decide +kernel

lemma clean_degree (x y z : Bool) (k : Fin 12) :
    localDeg (rail (selected x y z)) (clean x y z) (fun _ => true) k = 2 := by
  revert x y z k
  decide +kernel

end Hamilton.Network
