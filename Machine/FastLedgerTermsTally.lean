import FastLedgerTermsIndex

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Terms
open Strand
variable {b H I J D A R : α → ℕ} {a' b' d' e' r l : ℕ}
variable {ord wt variableSide : Bool} {u v : α → Digits.Code} {P Q : α → Prop}
namespace Scan
variable {d'' : ℕ} {p' : Pair}

theorem step (h : Cook.Inputs W) (hd : Num W.env D) (hi : Num W.env I)
    (ht : Num W.env (fun x ↦ done (W.N x) (D x) (I x))) :
    Num W.env (fun x ↦ done (W.N x) (D x) (I x+1)) := by
  apply (ht.add (Num.select (test h hd hi).val (Num.const 1) (Num.const 0))).eq
  intro x
  rw [done,done,sum_range_succ]

theorem tally (h : Cook.Inputs W) (hd : Num W.env D) :
    Issued W (fun x ↦ Codec.unsigned.pack (count (W.N x) (D x)))
      (fun x ↦ 2*size (W.N x) (D x)+3) := by
  have hn := amount h hd
  have hg := Group.Counter.fixed (S:=fun x i ↦ done (W.N x) (D x) i)
    (hn.add (Num.const 1)) hn (fun _ _ hi ↦ Nat.lt_succ_iff.mpr ((progress ..).trans hi))
    ((Num.const 0).eq (fun _ ↦ by simp only [done,range_zero,sum_empty]))
  have he := hg (by
    intro β U q i v _ hi hp
    have hu := step (h.extend v) (v.number hd) hi (hp.eq (fun y ↦ by rw [v.size]))
    exact hu.eq (fun y ↦ by rw [v.size]))
  exact he.output.eq (fun x ↦ congrArg Codec.unsigned.pack (complete ..))

theorem visit (h : Cook.Inputs W) (hd : Num W.env D) (hi : Num W.env I) :
    let a := fun x ↦ pair (W.N x) (D x) (I x)
    Num W.env (fun x ↦ (a x).1) ∧ Num W.env (fun x ↦ (a x).2) ∧
    Num W.env (fun x ↦ Fast.slot (D x) (a x)) := by
  obtain ⟨hl,hr⟩ := (keyIndex h hd hi).decode hd
  exact ⟨hl,hr,(Num.select (Flag.divides hd hl).val (hl.add hr) hl).mod hd⟩

end Scan
end Terms
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
