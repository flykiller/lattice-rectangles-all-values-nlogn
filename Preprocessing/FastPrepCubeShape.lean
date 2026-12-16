import FastPrepDimension

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 96000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Cubes
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {w' : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  Words.rowSigned

open Cells.Setup.Frame (arrLen arrTime)
noncomputable section

def segments := Codec.column.array 0
def planes := segments.array #[]
def blocks := planes.array #[]

def axis (N : ℕ) := 514*Short.radius N+1
def height (N : ℕ) := precision N+1
def segLen (N : ℕ) := arrLen (N.sqrt+1) vectorLength
def planeLen (N : ℕ) := arrLen (axis N) (segLen N)
def blockLen (N : ℕ) := arrLen (axis N) (planeLen N)
def totalLen (N : ℕ) := arrLen (height N) (blockLen N)

def segTime (N : ℕ) := (precision N+4)*(N.sqrt+1)+1
def planeTime (N : ℕ) := arrTime (axis N) (segTime N)
def blockTime (N : ℕ) := arrTime (axis N) (planeTime N)
def totalTime (N : ℕ) := arrTime (height N) (blockTime N)

def seg (l : ℕ) (w : Bool) (a i N j : ℕ) := CyclicRow.column orders N a i j l rfl w
def plane (l : ℕ) (w : Bool) (a N i : ℕ) :=
  Array.ofFn (fun j : Fin (axis N) ↦ seg l w a i N j.val)
def block (l : ℕ) (w : Bool) (N a : ℕ) :=
  Array.ofFn (fun i : Fin (axis N) ↦ plane l w a N i.val)

theorem segSize (l : ℕ) (w : Bool) (a i N j : ℕ) :
    (segments.pack (seg l w a i N j)).length = segLen N := by
  change (Codec.column.arrayWords _).length = _
  rw [fixedVector.length,seg,CyclicRow.column,(Build.fillSpec ..).1,scanSize]
  rfl

theorem planeSize (l : ℕ) (w : Bool) (a N i : ℕ) :
    (planes.pack (plane l w a N i)).length = planeLen N :=
  Frame.tabLength (axis N) (segSize l w a i N)

theorem blockSize (l : ℕ) (w : Bool) (N a : ℕ) :
    (blocks.pack (block l w N a)).length = blockLen N :=
  Frame.tabLength (axis N) (planeSize l w a N)

theorem totalSize (l : ℕ) (w : Bool) (N : ℕ) :
    (Codec.stack.pack (CyclicRow.cube orders N l rfl w)).length = totalLen N :=
  Frame.tabLength (e := blocks) (f := block l w N) (height N) (blockSize l w N)

end
end Cubes
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
