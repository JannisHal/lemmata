module

public import Lemmata.PerfectComm.Deterministic.Stack.Turing

@[expose] public section

/-! The two-tick invariant, including blank stacks, scratch tapes and
the final head positions. -/

namespace Lemmata.PerfectComm.StabGen.Turing
open StabGen.Stack (Bits Reg State Guard Instr)

variable {Q : Type}

theorem place (x : State) (i j : Reg) (w : Bits) :
    (x.set i w).get j = if j = i then w else x.get j := by
  cases i <;> cases j <;> simp [State.set,State.get]
  next a b =>
    by_cases h : b = a
    · simp [h]
    · simp [h,Stack.Mem.get_other (Ne.symm h)]

def lift (s : Option Q × State) : Configuration (Q ⊕ Q) := (s.1.map Sum.inl,store s.2)

def ready (op : Instr (Option Q)) (v : Tapes) : Tapes :=
  fun j =>
    match op with
    | .push i _ _ => if j = i then (v j).shift .left else v j
    | _ => v j

theorem prepare_ok (k : Q) (op : Instr (Option Q)) (v : Tapes) :
    (prepare k op (scan v)).apply v = (some (.inr k),ready op v) := by
  refine Prod.ext rfl (funext fun j => ?_)
  cases op <;> simp [prepare,Action.apply,ready,scan,Tape.act,Tape.same]
  all_goals first | rfl | split <;> rfl

theorem pop_cell (w : Bits) :
    (contents w).act none (if w.head?.isSome then .right else .stay) = contents w.tail := by
  cases w with
  | nil => exact Tape.idle (contents [])
  | cons b w => exact contents_pop w b

theorem perform_ok (op : Instr (Option Q)) (x : State) :
    let v := ready op (store x)
    (perform op (scan v)).apply v = lift (op.step x) := by
  cases op with
  | skip d => simp [ready,perform,scan,Action.apply,lift,Instr.step]
  | test t a b =>
    change (perform (.test t a b) (scan (store x))).apply (store x) = _
    simp only [perform,Action.apply,lift,Instr.step,test_store]
    exact Prod.ext rfl (funext fun j => Tape.idle _)
  | push i b d =>
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases h : j = i
    · subst j
      simp only [Action.apply,perform,ready,lift,Instr.step,store,State.push,
        place]
      exact contents_push _ _
    · simp only [Action.apply,perform,ready,h,lift,Instr.step,store,State.push,place,scan,
        ↓reduceIte]
      exact Tape.idle _
  | pop i d =>
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases h : j = i
    · subst j
      simp only [Action.apply,perform,ready,lift,Instr.step,store,State.pop,
        place,scan,contents_head,true_and]
      exact pop_cell _
    · simp only [Action.apply,perform,ready,lift,Instr.step,store,State.pop,
        place,scan,h,false_and,↓reduceIte]
      exact Tape.idle _

theorem two (M : Stack.Machine Q) (s : Option Q × State) :
    (simulate M).next^[2] (lift s) = lift (Stack.next M.code s) := by
  obtain ⟨_|k,x⟩ := s
  · rfl
  change (simulate M).next ((prepare k (M.code k) (scan (store x))).apply (store x)) = _
  rw [prepare_ok]
  exact perform_ok (M.code k) x

theorem many (M : Stack.Machine Q) (s : Option Q × State) (k : ℕ) :
    (simulate M).next^[2*k] (lift s) = lift ((Stack.next M.code)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,ih,two,
      Function.iterate_succ_apply' (Stack.next M.code)]

theorem simulate_ok (M : Stack.Machine Q) (u v : Bits) (k : ℕ)
    (h : M.execute u k = (none,Stack.st v [] [])) :
    (simulate M).run u (2*k) = (none,load v) := by
  rw [Machine.run,load_eq,load_eq]
  change (simulate M).next^[2*k] (lift (some M.start,Stack.st u [] [])) = _
  rw [many]
  exact congrArg lift h

end Lemmata.PerfectComm.StabGen.Turing
