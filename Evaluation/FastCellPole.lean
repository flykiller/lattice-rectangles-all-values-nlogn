import FastCellExtra
import FastCellRowMachine
import FastPoleGeometry
import FastRegEligible

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Pole
open Line Line.Fixed Level RegularCount Series
open TransferWidth (Fr Scalar)
variable {r : Row}

structure Bounds (N x : ℕ) (r : Row) : Prop where
  size : 2^32 ≤ N
  sample : x < grid N
  good : Online.GoodRow N r
  step : 0 < r.step

theorem Bounds.geometry (h : Bounds N x r) : RegularCount.Geometry (2*precision N) N x r :=
  let g := largeGrid h.size
  eligible g.pos h.sample h.good g.room g.prec

def ratioAt (N x : ℕ) (r : Row) := Series.ratio N x (denominator N) r

theorem Bounds.ratio (h : Bounds N x r) : Fr (50*precision N) (ratioAt N x r) := by
  have g := h.geometry
  have hl := g.room
  exact (ratioFields (g.raw g.start g.base) (g.raw g.step g.delta)
    (fun he ↦ polePhase (N:=N) (s:=x) h.step (congrArg Prod.fst he))).up (by omega)

inductive Arg where
  | sample | mesh | bits | start | step | last | base | delta

def addr : Arg → ℕ
  | .sample => 9
  | .mesh => 48
  | .bits => 50
  | .start => 68
  | .step => 69
  | .last => 70
  | .base => 71
  | .delta => 72

def inputs (N x : ℕ) (r : Row) : Arg → ℤ
  | .sample => x
  | .mesh => denominator N
  | .bits => precision N
  | .start => r.start
  | .step => r.step
  | .last => r.last
  | .base => r.base
  | .delta => r.delta

theorem bounded (h : Bounds N x r) (j : Arg) :
    Width.Small (12*precision N) (inputs N x r j) := by
  have g := h.geometry
  have hk := h.good.2.2.1
  have hl : 2*precision N ≤ 12*precision N := by omega
  have hb : 6*(2*precision N) ≤ 12*precision N := by omega
  cases j with
  | sample => exact (scalarNat g.sample).up hl
  | mesh => exact (scalarNat g.grid).up hl
  | bits => exact (scalarNat (g.prec.trans Nat.lt_two_pow_self.le)).up hl
  | start => exact (scalarNat (g.start.trans g.size)).up hl
  | step => exact (scalarNat (g.step.trans g.size)).up hl
  | last => exact (scalarNat (hk.trans g.size)).up hl
  | base => exact g.base.up hb
  | delta => exact g.delta.up hb

theorem load (hw : 0 < w) (h9 : M 9 = (x:Word w))
    (h48 : M 48 = (denominator N:Word w)) (h50 : M 50 = (precision N:Word w))
    (hr : Batch.results M 68 (RowRead.values r)) : Inputs addr (inputs N x r) 73 M := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := hr
  intro j
  cases j <;> simp only [addr,inputs,stored hw h0,stored hw h1,stored hw h2,
    stored hw h3,stored hw h4,Int.cast_natCast,h9,h48,h50] <;> decide

def phase (b u : Formula Arg) : PairTerm Arg :=
  let m := Formula.input Arg.mesh
  let x := Formula.input Arg.sample
  let p := Formula.input Arg.bits
  (0-b*(Formula.nat 2*p+Formula.nat 69)*m,(x*b-u*m)*Formula.nat 9*m)

def terms : List (Formula Arg) :=
  ratioTerms (phase (.input .start) (.input .base)) (phase (.input .step) (.input .delta))

theorem evaluated (N x : ℕ) (r : Row) :
    terms.map (Formula.eval (inputs N x r)) = fields (ratioAt N x r) := by
  have hm : (denominator N:ℤ) = Short.modulus N := by simp [denominator,Short.modulus]
  rw [terms,ratioEval]
  simp [pairEval,phase,inputs,ratioAt,Series.ratio,Series.rawPhase,precision,hm]

theorem valid (N x : ℕ) (r : Row) : Batch.valid (inputs N x r) terms := by
  apply ratioValid <;> simp [phase]

def run := Batch.fragment addr 73 terms
def base := Batch.scale 12 terms + 3

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr (inputs N x r) 73 M) (hb : Bounds N x r) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 73 (fields (ratioAt N x r)) ∧ Stable M T 73 (Batch.depth terms)) := by
  rw [← evaluated]
  exact Batch.works _ g h hi (valid N x r) (bounded hb) (by decide) (by decide) hc

end Cells.Pole
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
