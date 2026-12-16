import FastStoreArray

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec

def Family (d : Codec α) (v : ℕ → α) : Prop :=
  ∃ B, LogWidth B ∧ ∀ N, 2^32 ≤ N → Enclosed (B N) (d.pack (v N))

def Record (d : Codec ℕ) := Family d id

variable {x : ℕ → α} {y : ℕ → β} {a b : ℕ → ℕ}

theorem cost (h : LogWidth a) (g : LogWidth b) :
    LogWidth (fun N ↦ Enclosed.cost (a N) (b N)) :=
  ((h.add (h.mul g)).add (h.mul g)).add (LogWidth.fixed 1)

theorem Family.uniform (h : Family d x) :
    ∃ B : ℕ, ∀ N, 2^32 ≤ N → Enclosed (2^(B*precision N)) (d.pack (x N)) := by
  obtain ⟨_,⟨B,hB⟩,ht⟩ := h
  exact ⟨B,fun N hn ↦ (ht N hn).up (hB N hn)⟩

theorem Family.pair (g : Family d x) (h : Family e y) :
    Family (d.pair e) (fun N ↦ (x N,y N)) := by
  obtain ⟨B,b,hb⟩ := g
  obtain ⟨C,c,hc⟩ := h
  exact ⟨_,(b.add c).add (LogWidth.fixed 1),fun N hn ↦ (hb N hn).joined (hc N hn)⟩

theorem Family.via {z : ℕ → γ} (f : γ → α) (h : Family d (fun N ↦ f (z N))) :
    Family (d.via f) z := h

theorem Family.both {e : Codec α} (g : Family d x) (h : Family e x) :
    Family (d.both e) x := g.pair h

theorem Record.both {d e : Codec ℕ} (g : Record d) (h : Record e) :
    Record (d.both e) := Family.both g h

theorem Record.modes {t : Bool → Codec ℕ} (h : ∀ i, Record (t i)) :
    Record (Codec.modes t) := (h false).both (h true)

theorem unsigned (h : LogWidth a) : Family Codec.unsigned a := by
  refine ⟨_,h.add (LogWidth.fixed 1),fun N _ ↦ Enclosed.single ?_ (by omega)⟩
  rw [Int.natAbs_natCast]
  omega

theorem natural (h : LogWidth a) : Record (Codec.unsigned.via a) := unsigned h

theorem vector {v : ℕ → VecZ} (h : LogWidth a)
    (ht : ∀ N, 2^32 ≤ N → (v N).1.natAbs ≤ a N ∧ (v N).2.natAbs ≤ a N) :
    Family Codec.vec v := by
  refine ⟨_,h.add (LogWidth.fixed 2),?_⟩
  intro N hn
  obtain ⟨hl,hr⟩ := ht N hn
  exact Enclosed.cons (Enclosed.single (hr.trans (Nat.le_succ _)) (Nat.succ_pos _))
    (hl.trans (by omega))

theorem record {v : ℕ → α} (h : Family d v) : Record (d.via v) := h

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
