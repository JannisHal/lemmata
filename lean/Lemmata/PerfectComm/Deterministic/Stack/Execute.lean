module

public import Lemmata.PerfectComm.Deterministic.Stack.Control
public import Lemmata.PerfectComm.Deterministic.Stack.Compile

@[expose] public section

/-! Termination with a step count on finite control. No dynamic
allocation of control labels is needed, even inside a fold. -/

namespace Lemmata.PerfectComm.StabGen.Stack

variable {Q : Type} {code : Code Q} {p : Cmd} {x y z : State}
  {a b c : Option Q} {m n : ℕ}

def Instr.step (inst : Instr (Option Q)) (x : State) : Option Q × State :=
  match inst with
  | .skip d => (d,x)
  | .push i v d => (d,x.push i v)
  | .pop i d => (d,x.pop i)
  | .test t h l => (if t.test x then h else l,x)

def next (code : Code Q) : Option Q × State → Option Q × State
  | (none,x) => (none,x)
  | (some k,x) => (code k).step x

def Executes (code : Code Q) (a b : Option Q) (x y : State) (m : ℕ) : Prop :=
  ∃ k ≤ m, (next code)^[k] (a,x) = (b,y)

theorem Executes.single {k : Q} {i : Instr (Option Q)}
    (op : code k = i) (h : i.step x = (b,y)) :
    Executes code (some k) b x y 1 :=
  ⟨1,le_rfl,by change (code k).step x = _; rw [op,h]⟩

theorem Executes.trans (h : Executes code a b x y m) (g : Executes code b c y z n) :
    Executes code a c x z (m+n) := by
  obtain ⟨k,hk,eqk⟩ := h
  obtain ⟨l,hl,eql⟩ := g
  exact ⟨k+l,Nat.add_le_add hk hl,by rw [Nat.add_comm,Function.iterate_add_apply,eqk,eql]⟩

theorem Runs.exec (h : Runs p x y n) (link : Block code p a b) :
    Executes code a b x y n := by
  induction h generalizing a b with
  | skip | push | pop =>
    obtain ⟨k,rfl,op⟩ := link
    exact Executes.single op rfl
  | seq _ _ h g =>
    obtain ⟨u,l,r⟩ := link
    exact (h l).trans (g r)
  | yes test _ h =>
    obtain ⟨k,u,v,rfl,op,l,_⟩ := link
    exact (Executes.single op (by simp [Instr.step,test])).trans (h l)
  | no test _ h =>
    obtain ⟨k,u,v,rfl,op,_,r⟩ := link
    exact (Executes.single op (by simp [Instr.step,test])).trans (h r)
  | done test =>
    obtain ⟨k,u,rfl,op,_⟩ := link
    exact Executes.single op (by simp [Instr.step,test])
  | more test _ _ h g =>
    have tail := g link
    obtain ⟨k,u,rfl,op,l⟩ := link
    exact ((Executes.single op (by simp [Instr.step,test])).trans (h l)).trans tail
  | mono _ le h =>
    obtain ⟨i,hi,run⟩ := h link
    exact ⟨i,hi.trans le,run⟩

def Machine.execute (M : Machine Q) (u : Bits) (k : ℕ) : Option Q × State :=
  (next M.code)^[k] (some M.start,st u [] [])

theorem execute_ok (P : Binary.BitProg) (X : Binary.Cell) :
    ∃ k ≤ factor P * (P.execute X).2,
      (lower (compile P)).execute X.bits k = (none,st (P.execute X).1.bits [] []) := by
  have work := (implements P X [] [] []).exec (lower_ok (compile P))
  simpa only [List.append_nil,Executes,Machine.execute] using work

end Lemmata.PerfectComm.StabGen.Stack
