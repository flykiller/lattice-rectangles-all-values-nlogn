import FastLedgerUnits

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N a i j k K C : ℕ} {M T : Mem w} {s : Bank w}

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

structure Spec where
  length : ℕ
  amp : ℕ
  bits : ℕ

namespace Spec
def m (s : Spec) := Blue.level s.length
def L (s : Spec) := 2^s.m
def prod (s : Spec) := Blue.scaleBound s.m s.amp 0
def c (s : Spec) := s.L*(s.prod+1)
def H (s : Spec) := Blue.finalBits s.m s.amp s.bits
def G (s : Spec) := Blue.firstBits s.m s.amp 0 s.H
def xBits (s : Spec) := s.G + Blue.margin s.m s.amp
def yBits (s : Spec) := s.G + Blue.margin s.m 0
def zBits (s : Spec) := s.H + Blue.margin s.m s.prod
def leftBits (s : Spec) := s.xBits + Digits.extra (s.amp+1+1)
def lastBits (s : Spec) := s.bits + Digits.extra (1+s.c*1+1)
end Spec

structure Given (W : World α) (S : α → Spec) : Prop where
  length : Num W.env (fun x ↦ (S x).length)
  amp : Num W.env (fun x ↦ (S x).amp)
  bits : UnitAt W (fun x ↦ (S x).bits)
  pos : ∀ x, 0 < (S x).length

namespace Given
variable {S : α → Spec} (h : Given W S)
include h

theorem extend (v : Extends U W q) : Given U (fun y ↦ S (q y)) :=
  ⟨v.number h.length,v.number h.amp,h.bits.extend v,fun _ ↦ h.pos _⟩

theorem level : UnitAt W (fun x ↦ (S x).m) := UnitAt.depth h.length
theorem L : Num W.env (fun x ↦ (S x).L) := h.level.power
theorem prod : Num W.env (fun x ↦ (S x).prod) :=
  (h.L.mul (h.amp.add (Num.const 1))).mul (h.L.mul (Num.const (0+1)))

theorem c : Num W.env (fun x ↦ (S x).c) := h.L.mul (h.prod.add (Num.const 1))

theorem lastBits : UnitAt W (fun x ↦ (S x).lastBits) :=
  h.bits.add (UnitAt.guard (((Num.const 1).add (h.c.mul (Num.const 1))).add (Num.const 1)))

theorem H : UnitAt W (fun x ↦ (S x).H) :=
  (h.lastBits.add (UnitAt.guard ((h.c.add (Num.const 1)).add (Num.const 1)))).add (UnitAt.fixed 2)

theorem zBits : UnitAt W (fun x ↦ (S x).zBits) :=
  h.H.add (h.level.margin h.prod)

theorem G : UnitAt W (fun x ↦ (S x).G) :=
  (h.zBits.add (UnitAt.guard (((h.L.mul (h.amp.add (Num.const 1))).add
    (h.L.mul (Num.const (0+1)))).add (Num.const 1)))).add (UnitAt.fixed 2)

theorem xBits : UnitAt W (fun x ↦ (S x).xBits) := h.G.add (h.level.margin h.amp)
theorem yBits : UnitAt W (fun x ↦ (S x).yBits) := h.G.add (h.level.margin (Num.const 0))

theorem leftBits : UnitAt W (fun x ↦ (S x).leftBits) :=
  h.xBits.add (UnitAt.guard ((h.amp.add (Num.const 1)).add (Num.const 1)))
end Given
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
