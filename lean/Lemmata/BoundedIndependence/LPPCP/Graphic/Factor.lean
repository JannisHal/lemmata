module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Copies

/-! Explicit yes 2-factor. Delete one perfect matching of core edges;
keep every inserted path but no long chord. The matching proof encodes
both switch traversals and the four allowed pentagon patterns. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic
open Core

structure Factor {V : Type} (G : SimpleGraph V) where
  nb : V → Finset V
  two : ∀ x, (nb x).card = 2
  symm : ∀ {x y}, y ∈ nb x → x ∈ nb y
  sub : ∀ {x y}, y ∈ nb x → G.Adj x y

namespace Frame
variable {A R : Type} (P : Frame A R)

def report (s w : A → Bool) (j : R) (c : Color) := w (P.side j c) ^^ s (P.side j c)

/-- `w` is constant on a switch. The two private ends of a wire give the
same report. At every row the parity of the three reports is zero. -/
structure Legal (s w : A → Bool) : Prop where
  turn : ∀ a, w (P.pair a) = w a
  wire : ∀ a, (w (P.peer a) ^^ s (P.peer a)) = (w a ^^ s a)
  even : ∀ j, P.report s w j none = (P.report s w j (some false) ^^ P.report s w j (some true))

variable (s w : A → Bool)

def both (j : R) := P.report s w j (some false) && P.report s w j (some true)

def omitTap (j : R) (c : Color) : Core A R :=
  if P.report s w j c then
    match c with
    | none => tap j (some (P.report s w j (some true)))
    | some b => if P.both s w j then gate j b else tap j none
  else P.back s j c

def omitGate (j : R) (b : Bool) : Core A R :=
  if P.both s w j then tap j (some b) else gate j (!b)

def drop : Core A R → Core A R
  | pin a b => if b = w a then hub (P.center a b) else P.external s a b
  | hub a => if w a then pin a true else pin (P.pair a) false
  | tap j c => P.omitTap s w j c
  | gate j b => P.omitGate s w j b

lemma drop_mem (x : Core A R) : P.drop s w x ∈ P.base s x := by
  cases x with
  | pin a b => rw [drop,base]; split <;> simp
  | hub a => rw [drop,base]; split <;> simp
  | gate j b => rw [drop,omitGate,base]; split <;> simp
  | tap j c =>
    rw [drop,omitTap.eq_def]; split
    · cases c with
      | none => cases P.report s w j (some true) <;> simp [base]
      | some b => cases P.both s w j <;> simp [base]
    · exact P.back_mem ..

variable {P s w}
namespace Legal
variable (h : P.Legal s w)

lemma back_drop (j : R) (c : Color) (he : P.report s w j c = false) :
    P.drop s w (P.back s j c) = tap j c := by
  have hw : w (P.side j c) = s (P.side j c) := by simpa [report] using he
  simp [drop,hw,outlet]

include h in
lemma pin_drop (a : A) (b : Bool) : P.drop s w (P.drop s w (pin a b)) = pin a b := by
  by_cases hb : b = w a
  · subst b; cases h' : w a <;> simp [drop,center,h.turn,h']
  rw [drop,ite_eq_right hb]
  by_cases he : b = s a
  · have hh : s (P.peer a) ≠ w (P.peer a) := by
      intro hn; have hx := h.wire a; rw [hn] at hx
      have hw : w a = s a := by simpa using hx.symm
      exact hb (he.trans hw.symm)
    rw [he,external_on]; simp [dest,drop,hh]
  · have hw : w a = s a := by cases b <;> cases h₁ : s a <;> cases h₂ : w a <;> simp_all
    have hb' : b = !(s a) := (Bool.eq_or_eq_not b (s a)).resolve_left he
    rw [hb',external_off]; simp [drop,omitTap,report,hw,back]

include h in
lemma row_drop (j : R) (c : Color) : P.drop s w (P.drop s w (tap j c)) = tap j c := by
  by_cases hr : P.report s w j c = false
  · rw [drop,omitTap.eq_def,hr]; exact back_drop j c hr
  cases c with
  | none =>
    cases h₀ : P.report s w j (some false) <;> cases h₁ : P.report s w j (some true) <;>
      simp [drop,omitTap,both,h.even,h₀,h₁] at hr ⊢
  | some b =>
    cases b <;> cases h₀ : P.report s w j (some false) <;> cases h₁ : P.report s w j (some true) <;>
      simp [drop,omitTap,omitGate,both,h.even,h₀,h₁] at hr ⊢

include h in
theorem matching : Function.Involutive (P.drop s w) := by
  intro x; cases x with
  | pin a b => exact h.pin_drop a b
  | hub a => cases ha : w a <;> simp [drop,center,h.turn,ha]
  | tap j c => exact h.row_drop j c
  | gate j b =>
    cases b <;> cases h₀ : P.report s w j (some false) <;> cases h₁ : P.report s w j (some true) <;>
      simp [drop,omitTap,omitGate,both,h₀,h₁]
end Legal
end Frame

namespace Network
variable {A R : Type} (P : Network A R) (s w : A → Bool)

def chosen : P.V → Finset P.V
  | .inl x => (P.nb s (P.atCore x)).erase (P.atCore (P.drop s w x))
  | .inr ⟨l,i⟩ => {P.left l i,P.right l i}

lemma chosen_core (x y : Core A R) : P.atCore y ∈ P.chosen s w (P.atCore x) ↔
    y ≠ P.drop s w x ∧ y ∈ P.base s x := by
  rw [atCore,chosen,mem_erase,nb,P.attach_core]; simp [atCore]

lemma chosen_endpoint (l : Link A R) (i : P.Ix l) (x : Core A R) :
    P.atCore x ∈ P.chosen s w (P.mid l i) ↔ P.mid l i ∈ P.chosen s w (P.atCore x) := by
  have he := (P.line_core l i x).trans (P.attach_mid x (P.base s x) l i).symm
  rw [P.mem_line] at he
  simp only [atCore,mid,chosen,mem_insert,mem_singleton,mem_erase,nb,ne_eq,not_false_eq_true,
    reduceCtorEq,true_and,and_false,or_false] at he ⊢
  exact he

lemma path_symm {l k : Link A R} {i : P.Ix l} {j : P.Ix k}
    (he : P.mid k j ∈ P.chosen s w (P.mid l i)) : P.mid l i ∈ P.chosen s w (P.mid k j) := by
  have hk : k = l := by
    change P.mid k j ∈ ({P.left l i,P.right l i} : Finset _) at he
    rw [mem_insert,mem_singleton] at he
    rcases he with he|he
    · unfold left at he; split at he
      · contradiction
      · exact congrArg Sigma.fst (Sum.inr.inj he)
    · unfold right at he; split at he
      · contradiction
      · exact congrArg Sigma.fst (Sum.inr.inj he)
  subst k
  simp only [mid,chosen,mem_insert,mem_singleton] at he ⊢
  rcases he with he|he
  · right; apply (P.consecutive (i := j) (j := i) ?_).1.symm
    unfold left at he; split at he <;> simp [mid,atCore,Fin.ext_iff] at he; omega
  · left; apply (P.consecutive (i := i) (j := j) ?_).2.symm
    unfold right at he; split at he <;> simp [mid,atCore,Fin.ext_iff] at he; omega

/-- A spanning two-factor for every legal labeling, including all padded paths. -/
def factor (h : P.Legal s w) : Factor (P.graph s) where
  nb := P.chosen s w
  two := by
    rintro (x|⟨l,i⟩)
    · rw [chosen,card_erase_of_mem ((P.core s _ _).mpr (P.drop_mem s w x)),P.core_degree]
    · simp [chosen,P.ends_ne]
  sub := by
    rintro (x|⟨l,i⟩) y he
    · exact (mem_erase.mp he).2
    · apply P.mem_line.mpr; rw [chosen,mem_insert,mem_singleton] at he; tauto
  symm := by
    rintro (x|⟨l,i⟩) (y|⟨k,j⟩) he
    · obtain ⟨hne,hb⟩ := (P.chosen_core s w x y).mp he
      exact (P.chosen_core s w y x).mpr ⟨fun eq => hne (eq.symm ▸ (h.matching y).symm),P.base_symm s hb⟩
    · exact (P.chosen_endpoint ..).mpr he
    · exact (P.chosen_endpoint ..).mp he
    · exact P.path_symm s w he
end Network
end LPPCP.Graphic
