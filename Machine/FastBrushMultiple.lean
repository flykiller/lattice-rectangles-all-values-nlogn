import FastBrushDivisors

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Harmonic
open Line.ZTransform (load)
variable {I J : α → ℕ} {g m' r b : ℕ}

noncomputable def complete := Third.complete.both tape

theorem sizeNum (h : Cook.Inputs W) : Num W.env (fun x ↦ W.N x+1) := h.input.add (Num.const 1)
theorem visits (h : Cook.Inputs W) : Num W.env (fun x ↦ budget (W.N x)) :=
  (h.digits.add (Num.const 1)).mul h.input

structure Computed (W : World α) (I : α → ℕ) : Prop where
  a : Num W.env (fun x ↦ left (W.N x) (I x))
  b : Num W.env (fun x ↦ right (W.N x) (I x))
  j : Num W.env (fun x ↦ address (W.N x) (I x))
  guard : Terms.Flag W (fun x ↦ active (W.N x) (I x))

theorem numbers (h : Cook.Inputs W) (hi : Num W.env I)
    (hl : ∀ x, I x < budget (W.N x)) : Computed W I := by
  have hb : Num W.env (fun x ↦ base (W.N x) (I x)) := by
    refine Scale.shift (hi.div h.input) ⟨1,fun x _ ↦ ?_⟩
    rw [one_mul]
    exact height (by have := h.large x;omega) (hl x)
  have hw := h.input.div hb
  have hr := hi.mod h.input
  have ha := hb.add (hr.div hw)
  have hm := (hr.mod hw).add (Num.const 1)
  have hj := ha.mul hm
  exact ⟨ha,hm,hj.mod (sizeNum h),
    (Terms.Flag.lt ha ((Num.const 2).mul hb)).both (Terms.Flag.le hj h.input)⟩

theorem size (hn : 2^32 ≤ N) : N+1 ≤ 2*N := by omega
theorem space : Tapes.LinearSpace tape := Route.space (C:=2) (fun _ hn ↦ size hn)

theorem issue (h : Cook.Inputs W) (u : Tapes.Present W Third.tape) : Issued.Total W tape := by
  refine Route.run (C:=37) (sizeNum h) (visits h) (fun _ _ _ ↦ fits ..) ?_ ?_
  · intro N hn
    have := size hn
    have := work N
    have := Nat.le_mul_of_pos_right N (precisionPos N)
    omega
  · intro β U q i v hi hl
    have hb := h.extend v
    have y := numbers hb hi (fun y ↦ by rw [v.size];exact hl y)
    have hg := (Third.sizeNum hb).sub (Num.const 1)
    have ht := y.guard.both (Terms.Flag.le y.a hg)
    have hw := Arena.indexed (A:=Third.groups) (u.extend v) y.a
    exact ⟨y.j,V.select ht.val hw (V.const 0)⟩

theorem assembled : Arena.Recipe complete :=
  Issued.chain Third.assembled Route.measured space (fun h a ↦ issue h (Third.present a))

theorem prior (u : Tapes.Present W complete) : Tapes.Present W Roll.complete :=
  Third.prior u.split.1

theorem read (u : Tapes.Present W complete) (hi : Num W.env I)
    (hl : ∀ x, 0 < I x) (hu : ∀ x, I x ≤ W.N x) :
    V W.env (fun x ↦ load (MainFFT.divideScan (W.N x) (MainFFT.groups (W.N x))
      (Third.groups (W.N x))).data (I x)) :=
  (Route.get (s:=fun N ↦ N+1) (r:=budget) (a':=address) (f:=contribution) u.split.2 hi
    (fun x ↦ Nat.lt_succ_of_le (hu x))).eq (fun x ↦ same (hl x) (hu x))

end Harmonic
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
