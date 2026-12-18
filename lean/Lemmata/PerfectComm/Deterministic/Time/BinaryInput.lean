module

public import Lemmata.PerfectComm.Deterministic.Time.Execute
public import Lemmata.PerfectComm.Deterministic.Time.IO

@[expose] public section

/-! Transforming a Boolean adjacency matrix into the input tape. -/

namespace Lemmata.PerfectComm.StabGen.Time
open Finset

def Tape.adjacency (n : ℕ) (adj : Fin n → Fin n → Bool) : Tape :=
  let E := (univ : Finset (Fin n × Fin n)).filter (fun t => adj t.1 t.2)
  let L := E.image (fun t => Tape.pair (Tape.nat t.1.val) (Tape.nat t.2.val))
  Tape.pair (Tape.nat n) (Tape.frame (L.sort (· ≤ ·)))

theorem Tape.read_adjacency {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (h : ∀ i j, adj i j = true ↔ G.Adj i j) :
    (Tape.adjacency n adj).read = graphInput G := by
  let E := (univ : Finset (Fin n × Fin n)).filter (fun t => adj t.1 t.2)
  let L := E.image (fun t => Tape.pair (Tape.nat t.1.val) (Tape.nat t.2.val))
  have eq : E = edges G := by ext; simp [E,h,edges]
  have ord := Finset.map_sort (⟨read,read_inj⟩ : Tape ↪ Word) L (· ≤ ·) (· ≤ ·)
    (fun x _ y _ => (read_le x y).symm)
  rw [map_eq_image] at ord
  have H : L.image read = (edges G).image enc := by
    unfold L
    rw [eq,image_image]
    apply image_congr
    intro x _
    rw [Function.comp_apply,read_pair,read_nat,read_nat]
    rfl
  change read (pair (nat n) (frame (L.sort (· ≤ ·)))) = _
  rw [read_pair,read_nat,read_frame,graphInput,Codec.enc_pair,Codec.enc_set,Word.table,← H]
  exact congrArg (Word.pair _ ∘ Word.frame) ord

end Lemmata.PerfectComm.StabGen.Time
