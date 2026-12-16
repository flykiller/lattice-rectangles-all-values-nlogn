import FastLedgerPhaseTable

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
open Line.ZTransform
namespace Strand
open Spectrum
variable {S : α → Spec}

namespace Spec

def xRoots (s : Spec) := twiddle s.m 1 s.xBits
def yRoots (s : Spec) := twiddle s.m 1 s.yBits
def zRoots (s : Spec) := twiddle s.m (s.L-1) s.zBits

def square (s : Spec) (b : ℕ) := Array.ofFn fun i : Fin s.L ↦
  (Digits.phase (2*s.length) (i.val^2)).eval b

def front (s : Spec) := s.square s.leftBits
def back (s : Spec) := s.square s.lastBits
def kernel (s : Spec) := Array.ofFn fun i : Fin s.L ↦ (Blue.chirpCode s.length i.val).eval s.yBits

end Spec

def side (f : Spec → Array VecZ) := Codec.vecList.via f
def tables := (side Spec.xRoots).both ((side Spec.yRoots).both ((side Spec.zRoots).both
    ((side Spec.front).both ((side Spec.back).both (side Spec.kernel)))))

theorem tablesMeasure : Measured tables := by
  have hw (d e : Codec Spec) (h : Measured e) : Measured (d.both e) :=
    Measured.via (Measured.pair h d) _
  intro α W n V h
  exact hw (side Spec.xRoots) _ (hw (side Spec.yRoots) _ (hw (side Spec.zRoots) _
    (hw (side Spec.front) _ (hw (side Spec.back) _ (Measured.via vectorMeasure Spec.kernel)))))
      (a':=V) h

theorem tableSize (s : Spec) : (tables.pack s).length = 18*s.L+11 := by
  have hs (f : Spec → Array VecZ) : ((side f).pack s).length = 3*(f s).size+1 :=
    vectorWords _
  have both (d e : Codec Spec) : ((d.both e).pack s).length =
      (d.pack s).length + (e.pack s).length + 1 := by
    change (World.join _ _).length = _
    rw [World.join,List.length_cons,List.length_append]
  simp only [tables,both,hs,Spec.xRoots,Spec.yRoots,Spec.zRoots,twiddle,Spec.front,
    Spec.back,Spec.kernel,Spec.square,Array.size_ofFn,Spec.L]
  omega

variable {F : Spec → Array VecZ} {D : Codec Spec} {r : α → ℕ}

theorem prepend (h : Issued W (fun x ↦ Codec.vecList.pack (F (S x))) t)
    (g : Issued W (fun x ↦ D.pack (S x)) r) :
    Issued W (fun x ↦ ((side F).both D).pack (S x)) (fun x ↦ t x+r x+1) :=
  ⟨Emits.join (e:=Codec.vecList) (a':=fun x ↦ F (S x)) h.emit vectorMeasure g.emit,
    mergeBound h.small g.small⟩

end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
