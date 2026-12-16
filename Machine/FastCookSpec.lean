import FastCookLevels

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
open Safe Line.ZTransform
namespace Phases

structure Spec where
  count : ℕ → ℕ
  low : ℕ → ℕ
  guard : ℕ → ℕ
  start : ℕ → ℕ
  ratio : ℕ → VecZ

def fftSeed (N : ℕ) :=
  Seeds.digit (MainFFT.seedBits N) (Seeds.common (MainFFT.seedBits N)) true (-2) (MainFFT.len N)
def invSeed (N : ℕ) := Seeds.seeds N (ZTransform.high N)

def forward : Spec :=
  ⟨MainFFT.len,MainFFT.bits,fun N ↦ MainFFT.stages N+0+4,MainFFT.seedBits,fftSeed⟩
def inverse : Spec :=
  ⟨grid,workBits,ZTransform.extra,ZTransform.high,fun N => (invSeed N).1⟩
def radius : Spec :=
  ⟨fun N ↦ N+1,workBits,ZTransform.extra,fun N ↦ ZTransform.high N-Safe.levels N,
   fun N => (invSeed N).2⟩

namespace Spec
variable {p : Spec}

def highAt (p : Spec) (N : ℕ) := p.low N + p.guard N
def init (p : Spec) (N : ℕ) : VecZ := (2^p.start N,0)
def raw (p : Spec) (N i : ℕ) := ZTransform.term i (p.highAt N) (p.init N) (p.ratio N)
def states (p : Spec) (N : ℕ) := Array.ofFn fun i : Fin (p.count N+1) ↦ p.raw N i.val
def output (p : Spec) (N : ℕ) :=
  (ZTransform.progression (p.count N) (p.low N) (p.guard N) (p.init N) (p.ratio N)).2

structure Available (W : World α) (p : Spec) : Prop where
  size : Num W.env (fun x ↦ p.count (W.N x))
  scale : Shift W.env (fun x ↦ p.highAt (W.N x))
  offset : Shift W.env (fun x ↦ p.guard (W.N x))
  seed : Shift W.env (fun x ↦ p.start (W.N x))
  value : V (env W) (fun x ↦ p.ratio (W.N x))

theorem exportSize (p : Spec) (N : ℕ) : (p.output N).size = p.count N :=
  (progressionSpec ..).2.1

theorem readExport (hi : i < p.count N) :
    load (p.output N) i = shrink (2^p.guard N) (p.raw N i) :=
  (progressionSpec ..).2.2 i hi

theorem statesSize (p : Spec) (N : ℕ) : (p.states N).size = p.count N+1 := Array.size_ofFn

theorem readState (hi : i ≤ p.count N) : load (p.states N) i = p.raw N i := by
  simp [load,states,Array.getD_eq_getD_getElem?,Nat.lt_succ_iff.mpr hi]

theorem advance (p : Spec) (N i : ℕ) :
    p.raw N (i+1) = shrink (2^p.highAt N) (times (p.raw N i) (p.ratio N)) := by
  simp only [raw,ZTransform.term,Nat.fold_succ]

end Spec

theorem mainEq (N : ℕ) : forward.output N = MainFFT.makePhase N := rfl
theorem twiddleEq (N : ℕ) : inverse.output N = (Exact.tables N).twiddle := rfl
theorem radiusEq (N : ℕ) : radius.output N = (Exact.tables N).scale := rfl

end Phases
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
