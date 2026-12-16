import FastLedgerAxesWalk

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}

variable {R : Layer} {a' b' : Shape}

theorem pointRow (d r l : ℕ) (i : Ix a') (j : Ix b') :
    point d (Shape.both a' b').size r l (Tensor.join (i,j)).val =
      point d b'.size (i.val+a'.size*r) l j.val := by
  change point d (a'.size*b'.size) r l (j.val+b'.size*i.val) = _
  unfold point;ring

theorem pointCol (d r l : ℕ) (i : Ix a') (j : Ix b') :
    point d (Shape.both a' b').size r l (Tensor.join (i,j)).val =
      point (d*b'.size) a'.size r (l+d*j.val) i.val := by
  rw [pointRow]
  unfold point;ring

theorem low (hl : l < d') (hj : j < m) : l+d'*j < d'*m := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left d' hj)
  rw [Nat.mul_succ];omega

theorem exactPass (s : Shape) (dir : Bool) (H : ℕ) (hl : l < R.pitch) (r : ℕ) (i : Ix s) :
    (run dir H R s).vec (point R.pitch s.size r l i.val) =
      Tensor.pass dir H s R.amp (fun j ↦ R.vec (point R.pitch s.size r l j.val)) i := by
  induction s generalizing R r l with
  | one => rfl
  | axis m => exact along hl _ _ _ i
  | both a b ih ig =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (Tensor.join (a:=a) (b:=b)).surjective i
    let T := run dir H R b
    have hc : T.pitch = R.pitch*b.size := (controls ..).1
    have ha : T.amp = grow b R.amp := (controls ..).2
    have ht : l+R.pitch*j.val < T.pitch := by rw [hc];exact low hl j.isLt
    have hu := ih ht r i
    rw [hc,ha] at hu
    rw [both,pointCol,hu,splitPass]
    apply congrArg (fun f ↦ Tensor.pass dir H a (grow b R.amp) f i)
    funext u
    rw [← pointCol,pointRow]
    have hz := ig hl (u.val+a.size*r) j
    simp only [pointRow]
    exact hz

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
