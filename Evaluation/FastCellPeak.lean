import FastCellLevel
import FastCellNear

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Peak
open Line Line.Fixed Series RegularCount
open TransferWidth (Fr Scalar)
variable {f : Fraction}

inductive Arg where
  | real | imag | den

def addr : Arg → ℕ
  | .real => 77
  | .imag => 78
  | .den => 79

def inputs (f : Fraction) : Arg → ℤ
  | .real => f.re
  | .imag => f.im
  | .den => f.den

theorem bounded (hf : Fr (54*precision N) f) (j : Arg) :
    Width.Small (54*precision N) (inputs f j) := by
  cases j with
  | real => exact hf.re
  | imag => exact hf.im
  | den => exact hf.den

theorem load (hw : 0 < w) (hf : Batch.results M 77 (fields f)) :
    Inputs addr (inputs f) 81 M := by
  obtain ⟨h0,h1,h2,_⟩ := hf
  intro j
  cases j <;> simp only [addr,inputs,stored hw h0,stored hw h1,stored hw h2] <;> decide

def terms : List (Formula Arg) :=
  let x := Formula.magnitude (.input Arg.real)
  let y := Formula.magnitude (.input Arg.imag)
  let z := Formula.input Arg.den
  [Formula.quot (Formula.larger z (Formula.larger x y)) z]

def scale (f : Fraction) := (max f.den (max |f.re| |f.im|))/f.den

theorem positive (hp : 0 < f.den) : 1 ≤ scale f := by
  rw [scale,Int.le_ediv_iff_mul_le hp,one_mul]
  exact le_max_left _ _

theorem evaluated (f : Fraction) :
    terms.map (Formula.eval (inputs f)) = [scale f] := by simp [terms,inputs,scale]

theorem valid (hp : 0 < f.den) : Batch.valid (inputs f) terms := by
  simp [Batch.valid,terms,inputs,hp]

theorem oppositeLevel (f : Fraction) :
    Series.levelIndex (Series.opposite f) = Series.levelIndex f := by
  simp [Series.levelIndex,Series.opposite]

def batch := Batch.fragment addr 81 terms
def base := Batch.scale 54 terms + 3
def run := batch.seq (levelBlock 81 82)

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr (inputs f) 81 M) (hf : Fr (54*precision N) f) (hc : base ≤ c) :
    batch.Works a c m N s M (fun T ↦
      Batch.results T 81 [scale f] ∧ Stable M T 81 (Batch.depth terms)) := by
  rw [← evaluated]
  exact Batch.works _ g h hi (valid hf.pos) (bounded hf) (by decide) (by decide) hc

theorem execute (g : Size N w a c) (h : Ready m N s M)
    (hi : Batch.results M 77 (fields f)) (hf : Fr (54*precision N) f) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      (T 82).val = Series.levelIndex f ∧ (T 83).val = 2^Series.levelIndex f ∧
        Stable M T 81 (max 3 (Batch.depth terms))) := by
  have hw : 0 < w := Nat.zero_lt_of_lt g.digits.1
  have hn := g.large
  refine (machine g h (load hw hi) hf hc).seq ?_
  intro t T ht hx
  obtain ⟨⟨he,_⟩,hs⟩ := hx
  have hp := positive hf.pos
  have hv : (T 81).val = (scale f).toNat :=
    uintOfDecoded hw (he.trans (Int.toNat_of_nonneg (by omega)).symm)
  refine (levelRun g ht (by omega : 81 < N) (by omega : 82+1 < N) (by omega)).weaken ?_
  intro U hu
  obtain ⟨ha,hb,hc'⟩ := hu
  rw [hv] at ha hb
  refine ⟨ha,hb,?_⟩
  intro k hk hk'
  rw [hc' k (by omega) (by omega),hs k hk (by omega)]

end Cells.Peak
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
