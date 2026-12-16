import FastLedgerPrepare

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

structure LineData where
  cfg : Spec
  raw : ℕ → VecZ

def stage (m p A b : ℕ) (f : ℕ → Digits.Code) : Spectrum.Job :=
  let r := b + Blue.margin m A
  ⟨r,2^m,twiddle m p r,Array.ofFn (fun i : Fin (2^m) ↦ (f i.val).eval r),m⟩

theorem stageValue (m p A b : ℕ) (f : ℕ → Digits.Code) :
    (stage m p A b f).output = (Blue.stage m p A f b).data := rfl

namespace LineData
def digits (u : LineData) (i : ℕ) := liftZ u.cfg.bits u.cfg.amp (u.raw i)
def input (u : LineData) := Blue.inputCode u.cfg.length u.digits
def first (u : LineData) := stage u.cfg.m 1 u.cfg.amp u.cfg.G u.input
def second (u : LineData) := stage u.cfg.m 1 0 u.cfg.G (Blue.chirpCode u.cfg.length)
def left (u : LineData) := Blue.stage u.cfg.m 1 u.cfg.amp u.input u.cfg.G
def right (u : LineData) := Blue.stage u.cfg.m 1 0 (Blue.chirpCode u.cfg.length) u.cfg.G
def dot (u : LineData) (i : ℕ) := Digits.mul
  (Blue.fromBuffer u.cfg.m u.cfg.amp u.cfg.G u.left i)
  (Blue.fromBuffer u.cfg.m 0 u.cfg.G u.right i)
def third (u : LineData) := stage u.cfg.m (u.cfg.L-1) u.cfg.prod u.cfg.H u.dot
def inverse (u : LineData) := Blue.inverseStage u.cfg.m u.cfg.amp 0 u.cfg.H u.left u.right
def finish (u : LineData) (i : ℕ) :=
  Blue.finishAt u.cfg.m u.cfg.length u.cfg.amp u.cfg.H u.cfg.bits u.inverse i

theorem xEq (u : LineData) : u.first.output = u.left.data := rfl
theorem yEq (u : LineData) : u.second.output = u.right.data := rfl
theorem zEq (u : LineData) : u.third.output = u.inverse.data := rfl

theorem final (u : LineData) (hi : i < u.cfg.length) :
    load (Blue.execute u.cfg.length u.cfg.amp u.cfg.bits u.digits).data i = u.finish i := by
  simp only [Blue.execute]
  rw [ZTransform.loadFn _ hi]
  rfl

end LineData

variable {F : α → LineData}

structure ReadyLine (W : World α) (F : α → LineData) : Prop where
  setup : Given W (fun x ↦ (F x).cfg)
  phases : Packed W tables (fun x ↦ (F x).cfg)
  read : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < (F (q y)).cfg.length) →
    V U.env (fun y ↦ (F (q y)).raw (i y))

theorem ReadyLine.extend (h : ReadyLine W F) (v : Extends U W q) :
    ReadyLine U (fun y ↦ F (q y)) :=
  ⟨h.setup.extend v,h.phases.extend v,fun u ↦ h.read (u.trans v)⟩

end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
