module

public import Lemmata.PerfectComm.Deterministic.Time.Tables

@[expose] public section

/-! A function on a finite domain is stored as the set of its input/output
pairs. Access is by an explicit search through the table. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

variable {A B : Type} [Fintype A] {m n : ℕ}

def tab (d : A → B) : Finset (A × B) := univ.image fun x => (x,d x)

@[simp] theorem mem_tab {d : A → B} {z : A × B} : z ∈ tab d ↔ z.2 = d z.1 := by
  rcases z with ⟨x,y⟩
  simp [tab,eq_comm]

theorem tab_inj : Function.Injective (tab (A:=A) (B:=B)) := by
  intro d e h
  funext x
  exact mem_tab.mp (show (x,d x) ∈ tab e by simp [← h])

@[simp] theorem card_tab (d : A → B) : (tab d).card = Fintype.card A := by
  rw [tab,card_image_of_injective,card_univ]
  exact fun _ _ h => (Prod.mk.inj h).1

variable [Codec A] [Codec B]

instance : Codec (A → B) := ⟨fun d => enc (tab d), Codec.inj.comp tab_inj⟩

theorem Size.funBound {d : A → B} (h : Size (univ : Finset A) n)
    (g : ∀ x, Size (d x) m) : Size d (Fintype.card A*(n+m+1+1)) := by
  change Size (tab d) _
  rw [← card_tab d]
  apply Size.set
  rintro ⟨x,y⟩ m
  have eq : y = d x := mem_tab.mp m
  subst y
  exact Size.pair (Size.of_mem h (mem_univ _)) (g _)

theorem Size.lookup {d : A → B} (h : Size d n) (x : A) : Size (d x) n :=
  (Size.of_mem (S:=tab d) (x:=(x,d x)) h (by simp)).split.2

variable [∀ i, Fintype (α i)] {d : ∀ i, α i → β i}

theorem Short.lookup (h : Short s d) (x : ∀ i, α i) :
    Short s (fun i => d i (x i)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => Size.lookup (d:=d i) (hc i) (x i)⟩

theorem Short.allBits {d : ∀ i, α i → ℝ} (h : Short s d) :
    ∃ c, ∀ i x, Bits (d i x) (budget s c i) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i x => Fits.of_cell (Size.lookup (d:=d i) (hc i) x)⟩

theorem Known.table (h : Known s d) : Known s (fun i => tab (d i)) := h

theorem Known.lookup (h : Known s d) (g : Known s u) : Known s (fun i => d i (u i)) := by
  have rows := h.table.filter (fun i z => z.1 = u i)
    (fun {_ _ _} r {_} k _ => k.fst.eq (g.pull r))
  have one : Known s (fun i => (u i,d i (u i))) := by
    apply rows.unique (fun _ => by simp)
    intro i z hz
    obtain ⟨hz,hx⟩ := mem_filter.mp hz
    exact Prod.ext hx ((mem_tab.mp hz).trans (congrArg _ hx))
  exact one.snd

theorem Known.tabulate (h : Known s (fun i => (univ : Finset (α i))))
    (d : ∀ i, α i → β i)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → Known t (fun j => d (f j) (u j))) :
    Known s d :=
  h.image (fun i x => (x,d i x)) (fun {_ _ _} r {_} k _ => k.pair (body r k))

theorem Known.domain (h : Known s d) : Known s (fun i => (univ : Finset (α i))) := by
  apply (h.table.image (fun _ z => z.1) (fun {_ _ _} _ {_} k _ => k.fst)).congr
  intro i
  ext x
  simp [tab]

theorem Known.constant (h : Known s (fun i => (univ : Finset (α i)))) (g : Known s v) :
    Known s (fun i (_ : α i) => v i) :=
  h.tabulate _ (fun {_ _ _} r {_} _ => g.pull r)

omit [∀ i, Fintype (α i)] in
theorem Known.univSubtype {S : ∀ i, Finset (α i)} (h : Known s S) :
    Known s (fun i => (univ : Finset ↥(S i))) := by
  apply h.attach.congr
  intro i
  ext
  simp

end Lemmata.PerfectComm.StabGen.Time
