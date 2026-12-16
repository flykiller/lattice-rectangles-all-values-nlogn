import FastReapWidth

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
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Pass
variable {ord : Bool} {r : ℕ} {u : ℕ × ℕ} {f : Rectangles.Sieve.Table}
variable {I J : α → ℕ}
open Ledger.Group

theorem factor (ord : Bool) (hi : Num W.env I) :
    Z W.env (fun x ↦ Rectangles.Sieve.factor ord (I x)) := by
  cases ord
  · exact Z.const 1
  · exact hi.val

theorem numbers (h : Cook.Inputs W) (hi : Num W.env I)
    (hl : ∀ x, I x < Harmonic.budget (W.N x)) :
    Harmonic.Computed W (fun x ↦ cursor (W.N x) (I x)) :=
  Harmonic.numbers h ((Harmonic.visits h).sub (hi.add (Num.const 1))) (fun x ↦ inside (hl x))

theorem fetch (u : Packed W Bins.code (fun x ↦ column (W.N x) ord (I x))) (hj : Num W.env J)
    (hl : ∀ x, J x < W.N x+1) : Z W.env (fun x ↦ state (W.N x) ord (I x) (J x)) :=
  Bins.load (p:=fun x ↦ W.N x+1) (f:=fun x ↦ state (W.N x) ord (I x)) u hj hl

theorem point (h : Cook.Inputs W) (u : Tapes.Present W Flags.complete) (hi : Num W.env I)
    (hl : ∀ x, I x < Harmonic.budget (W.N x))
    (g : Packed W Bins.code (fun x ↦ column (W.N x) ord (I x))) :
    Num W.env (fun x ↦ Bins.entry (W.N x+1) (addr (W.N x) (I x))) ∧
    Z W.env (fun x ↦ rhs (W.N x) ord (I x)) := by
  have hc := numbers h hi hl
  have he := Flags.enabled h u hc
  have ha := fetch g hc.j (fun _ ↦ addrLt ..)
  have hb := fetch g (hc.b.mod (Harmonic.sizeNum h)) (fun _ ↦ inputLt ..)
  have hz := Z.select he.val ((factor ord hc.a).mul hb) (Z.const 0)
  exact ⟨((Harmonic.sizeNum h).add hc.j).add (Num.const 1),ha.sub hz⟩

theorem plan (h : Cook.Inputs W) (u : Tapes.Present W Flags.complete) (ord : Bool) :
    Patch.Plan W Bins.code (fun x ↦ Harmonic.budget (W.N x))
      (fun x ↦ column (W.N x) ord) := by
  refine ⟨Harmonic.visits h,fun _ _ _ ↦ (Bins.len ..).trans (Bins.len ..).symm,short h ord,?_⟩
  intro β U q i v hi hl g
  have he : U.N = (fun y ↦ W.N (q y)) := funext v.size
  have hh : Packed U Bins.code (fun y ↦ column (U.N y) ord (i y)) := by rw [he];exact g
  obtain ⟨ha,hb⟩ := point (h.extend v) (u.extend v) hi (fun y ↦ by rw [he];exact hl y) hh
  rw [he] at ha hb
  exact ⟨_,_,ha,hb,fun y ↦ patch ord (hl y)⟩

end Pass
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
