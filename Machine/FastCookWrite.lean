import FastCookRows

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe WindowDigits
namespace Weights
variable {b : ℕ → ℕ} {B I J : α → ℕ} {H : ℕ}

theorem rows (h : Params W b) (s : Tapes.Present W (trig b)) :
    Sequential W lineCode #[] (fun x ↦ work (W.N x) (scaleAt b (W.N x)))
      (fun x ↦ Params.price (W.N x)) := by
  refine ⟨h.root.eq (fun x => (workSize ..).symm),?_,?_⟩
  · apply h.initial.emit.eq
    intro x; rw [readRow (h.rootPos x)]
  · intro β U q i v _ hl r
    have hu (y : β) : i y+1 < (W.N (q y)).sqrt := (hl y).trans_eq (workSize ..)
    have rr : Packed U lineCode (fun y ↦ lineAt (U.N y) (scaleAt b (U.N y)) (i y)) :=
      r.eq (fun y => by rw [v.size,readRow (Nat.lt_of_succ_lt (hu y))])
    have ht := (updateRow (h.extend v) (s.extend v) rr).emit
    rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at ht
    apply ht.eq
    intro y
    rw [readRow (hu y)]

theorem elapsed (hn : 2^32 ≤ N) (H : ℕ) :
    (Params.price N+4)*(work N H).size+1 ≤ 10*N := by
  have := Nat.sqrt_le N
  have := Nat.sqrt_le_self N
  rw [workSize,Params.price,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

theorem makeWhole (h : Params W b) (s : Tapes.Present W (trig b)) : Tapes.Makes W (whole b) := by
  apply Tapes.Makes.ofLinear (k:=10)
  apply ((rows h s).emit (Measured.array fixed.measured (0,0))).bound
  intro x hn
  exact elapsed hn _

def data (b : ℕ → ℕ) := (trig b).both (whole b)

theorem dataBound (h : BSize.Linear b) : Tapes.Bound (data b) :=
  (trigBound h).both (tableBound h)

theorem makeData (h : Params W b) : Tapes.Makes W (data b) :=
  h.makeTrig.join (trigBound h.width).measured (fun v t => makeWhole (h.extend v) t)

theorem finalRow (h : Params W b) (a : Tapes.Present W (whole b)) :
    Packed W lineCode (fun x ↦ lineAt (W.N x) (scaleAt b (W.N x)) ((W.N x).sqrt-1)) := by
  have hr := Tapes.Present.via a
  have hl (x : α) : (W.N x).sqrt-1 < (W.N x).sqrt := by have := h.rootPos x; omega
  apply (Packed.getD (e:=lineCode) hr (h.root.sub (Num.const 1))
    (fun x ↦ (hl x).trans_eq (workSize ..).symm) #[]).eq
  intro x
  rw [readRow (hl x)]

theorem diagonal (h : Params W b) (a : Tapes.Present W (whole b))
    (hi : Num W.env I) (ht : ∀ x, I x < (W.N x).sqrt) :
    Z W.env (fun x ↦ (traceArray (W.N x) (scaleAt b (W.N x))).getD (I x) 0) := by
  have r := readAt (finalRow h a) hi ht
  exact (r.1.re.add r.2.im).eq (fun x ↦ (trace (ht x) _).symm)

end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
