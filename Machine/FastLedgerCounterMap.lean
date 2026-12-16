import FastLedgerCounter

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

theorem smallNatWord (hn : Num W.env n) (hl : ∀ x, p x ≤ n x) :
    Limited W (fun x ↦ Codec.unsigned.pack (p x)) := by
  obtain ⟨d,hd⟩ := Strand.Estimate.size hn
  refine ⟨d,fun x hx ↦ Enclosed.single (z:=((p x):ℤ)) ?_ ?_⟩
  · rw [Int.natAbs_natCast]
    exact (hl x).trans (hd _ hx)
  · exact Nat.one_le_pow _ _ (by decide)

namespace Counter
variable {r' b : α → ℕ} {S : α → ℕ → ℕ}

theorem Loop.map (h : Loop W r' b n S) (limit : Num W.env t)
    (ht : ∀ x, p x ≤ t x)
    (g : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      Num U.env (fun y ↦ n (q y)) → Num U.env (fun y ↦ S (q y) (n (q y))) →
        Num U.env (fun y ↦ p (q y))) :
    Issued W (fun x ↦ Codec.unsigned.pack (p x)) (fun x ↦ 2*n x+3) := by
  have hw : Writer W (fun x ↦ [(p x:ℤ)]) (fun x ↦ OneLoop.time (n x)+1) := by
    refine h.machine.writer.mapOne h.machine.narrow ?_
    intro β U q v hv
    have hu := h.read (i:=fun y ↦ n (q y)) v (fun _ ↦ le_rfl) hv
    exact (g v hu.1 hu.2).val
  exact ⟨hw.emit.bound (by intro x _;rw [OneLoop.time];omega),smallNatWord limit ht⟩

theorem Loop.output (h : Loop W r' b n S) :
    Issued W (fun x ↦ Codec.unsigned.pack (S x (n x))) (fun x ↦ 2*n x+3) :=
  h.map h.radix (fun x ↦ (h.short x _ le_rfl).le) (fun _ _ g ↦ g)

theorem Loop.steps (h : Loop W r' b n S) :
    Issued W (fun x ↦ Codec.unsigned.pack (n x)) (fun x ↦ 2*n x+3) :=
  h.map h.ceiling h.range (fun _ g _ ↦ g)

theorem fixed {r' : α → ℕ} (hr : Num W.env r') (hn : Num W.env n)
    (hs : ∀ x, ∀ i ≤ n x, S x i < r' x)
    (hz : Num W.env (fun x ↦ S x 0))
    (hf : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ},
      Extends U W q → (∀ y, i y < n (q y)) → Num U.env i →
      Num U.env (fun y ↦ S (q y) (i y)) → Num U.env (fun y ↦ S (q y) (i y+1))) :
    Loop W r' n n S :=
  ⟨hr,hn,fun _ ↦ le_rfl,hs,hz,fun v _ hi _ ↦ Codec.testLt hi (v.number hn),hf⟩

end Counter
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
