import FastLedgerAxesRun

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
namespace Convolve
open Line.ZTransform Strand Ledger.Axes
variable {d' e' r l b H A : ℕ} {dir : Bool}

structure Job where
  shape : Shape
  bits : ℕ
  a : ℕ
  b : ℕ
  first : ℕ → Digits.Code
  second : ℕ → Digits.Code

namespace Job

def extraBits (J : Job) := Digits.extra (Tensor.guard J.shape J.a J.b)
def work (J : Job) := J.bits+J.extraBits
def left (J : Job) : Axes.Task :=
  ⟨J.shape,J.work,J.a+1,fun i ↦ (J.first i).eval J.work⟩
def right (J : Job) : Axes.Task :=
  ⟨J.shape,J.work,J.b+1,fun i ↦ (J.second i).eval J.work⟩
def amplitude (J : Job) := grow J.shape (J.a+1)*grow J.shape (J.b+1)+1
def maxAmp (J : Job) := grow J.shape J.amplitude

def inverse (J : Job) : Axes.Task :=
  ⟨J.shape,J.work,J.amplitude,fun i ↦ Tensor.cross J.work
    ((J.left.layer false J.left.steps).vec i)
    ((J.right.layer false J.right.steps).vec i)⟩

def answer (J : Job) (i : ℕ) :=
  Tensor.finish J.shape.size J.work J.maxAmp J.extraBits ((J.inverse.layer true J.inverse.steps).vec i)

def result (J : Job) := Array.ofFn fun i : Ix J.shape ↦ J.answer i.val

theorem point (J : Job) (i : Ix J.shape) :
    J.answer i.val = executeAll J.shape J.a J.b J.bits
      (fun j ↦ J.first j.val) (fun j ↦ J.second j.val) i := by
  rw [answer,J.inverse.exact true i]
  simp only [executeAll,Tensor.initial,rememberEq]
  have hl (j : Ix J.shape) := J.left.exact false j
  have hr (j : Ix J.shape) := J.right.exact false j
  simp only [inverse,hl,hr]
  rfl

theorem exact (J : Job) : J.result =
    material J.shape J.a J.b J.bits (fun j ↦ J.first j.val) (fun j ↦ J.second j.val) := by
  rw [materialEq,result]
  exact congrArg Array.ofFn (funext J.point)

end Job

def group (hk : 0 < k) (A B H : ℕ) (f g : Poles.U k → Digits.Code) : Job :=
  ⟨(Machine.Mixed.radix hk).shape,H,A,B,
    fun i ↦ f (Machine.Mixed.read (Machine.Mixed.tables hk) i),
    fun i ↦ g (Machine.Mixed.read (Machine.Mixed.tables hk) i)⟩

theorem groupEq (hk : 0 < k) (A B H : ℕ) (f g : Poles.U k → Digits.Code) :
    (group hk A B H f g).result =
      Tensor.groupArray (Machine.Mixed.radix hk) (Machine.Mixed.tables hk) A B H f g :=
  Job.exact _

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
