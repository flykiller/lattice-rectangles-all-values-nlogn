import FastPrepHeader

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World World.Directory
namespace Initial
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt Radial.points


/-- The arithmetic tables constrain only part of the interval before the directory.
    The rest of the initial memory may contain any words. -/
structure Input where
  N : ℕ
  space : ℕ
  initial : Image
  room : extent N ≤ space

def startFrame : Frame Input := ⟨Input.N,Input.space,Input.initial⟩

def fromMemory (hm : extent N ≤ m) (M : Mem w) : Input :=
  ⟨N,m,fun i ↦ ((M i).val:ℤ),hm⟩

theorem inputSound (hn : 2^32 ≤ N) (hm : extent N ≤ m) (M : Mem w) :
    startFrame.Sound (fromMemory hm M) :=
  ⟨hn,(Nat.le_add_right _ _).trans hm⟩

theorem inputMatches (hm : extent N ≤ m) (h : Blank N M) :
    startFrame.Matches (fromMemory hm M) M := by
  refine ⟨h.1,?_⟩
  intro i _ _
  change M i = (((M i).val:ℤ):Word w)
  rw [Int.cast_natCast,castVal]

theorem bothLength (d e : Codec ℕ) (N : ℕ) :
    ((d.both e).pack N).length = (d.pack N).length+(e.pack N).length+1 :=
  Codec.pairLength d e (N,N)

theorem headerRoom (N : ℕ) : divisionSpace N+3+17 ≤ extent N := by
  unfold extent words layout common
  rw [bothLength,bothLength,bothLength,Frame.headerLength]
  omega

def origin (x : Input) := divisionSpace x.N+3

theorem headerLocated : startFrame.rooted.Located origin (fun _ ↦ 17) := by
  refine ⟨?_,fun x _ ↦ (headerRoom x.N).trans x.room,?_⟩
  · intro x _
    exact (Nat.le_add_right (base x.N) _).trans ((baseBelow x.N).trans (Nat.le_add_right _ _))
  · have hn := startFrame.rooted.beforeInput origin
    exact (((Num.const 3).mul hn).add (Num.const 2)).add (Num.const 3)

end Initial
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
