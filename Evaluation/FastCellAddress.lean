import FastCellPeak
import FastInterpNormalize

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N i j x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Address
open Line Line.Fixed Series RegularCount
open TransferWidth (Fr Scalar)
variable {f : Fraction} {r : Row}

inductive Arg where
  | radius | real | imag | den | power

def addr : Arg → ℕ
  | .radius => 49
  | .real => 77
  | .imag => 78
  | .den => 79
  | .power => 83

def inputs (N : ℕ) (f : Fraction) : Arg → ℤ
  | .radius => Short.radius N
  | .real => f.re
  | .imag => f.im
  | .den => f.den
  | .power => 2^Series.levelIndex f

theorem bounded (hn : 2^32 ≤ N) (hf : Fr (54*precision N) f) (j : Arg) :
    Width.Small (54*precision N) (inputs N f j) := by
  cases j with
  | radius => exact (largeGrid hn).rad.up (by omega)
  | real => exact hf.re
  | imag => exact hf.im
  | den => exact hf.den
  | power => exact (scalarPowTwo _).up (InterpWidth.level hf)

theorem load (hw : 0 < w) (h49 : M 49 = (Short.radius N:Word w))
    (hf : Batch.results M 77 (fields f)) (h83 : (M 83).val = 2^Series.levelIndex f) :
    Inputs addr (inputs N f) 84 M := by
  obtain ⟨h0,h1,h2,_⟩ := hf
  have he : M 83 = (2:Word w)^Series.levelIndex f := by
    conv => lhs; rw [← castVal (M 83),h83,Nat.cast_pow,Nat.cast_ofNat]
  intro j
  cases j <;> simp only [addr,inputs,stored hw h0,stored hw h1,stored hw h2,
    Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,h49,he] <;> decide

def indexTerm (x : Formula Arg) : Formula Arg :=
  let v := Formula.input Arg.radius
  let d := Formula.input Arg.den * Formula.input Arg.power
  Formula.clamp (Formula.round (x*Formula.nat 128*v) d+Formula.nat 257*v)

def terms : List (Formula Arg) :=
  let x := Formula.input Arg.real
  let y := Formula.input Arg.imag
  [indexTerm (0-x),indexTerm (0-y),indexTerm x,indexTerm y]

def values (N : ℕ) (f : Fraction) : List ℤ :=
  let a := Series.levelIndex f
  let v := fun u ↦ (Series.cellIndex N a u f.den : ℤ)
  [v (-f.re),v (-f.im),v f.re,v f.im]

theorem evaluated (N : ℕ) (f : Fraction) :
    terms.map (Formula.eval (inputs N f)) = values N f := by
  simp [terms,indexTerm,values,inputs,Series.cellIndex]

theorem valid (hp : 0 < f.den) (N : ℕ) : Batch.valid (inputs N f) terms := by
  simp [Batch.valid,terms,indexTerm,inputs]
  positivity

def run := Batch.fragment addr 84 terms
def base := Batch.scale 54 terms + 3

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr (inputs N f) 84 M) (hf : Fr (54*precision N) f) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 84 (values N f) ∧ Stable M T 84 (Batch.depth terms)) := by
  rw [← evaluated]
  exact Batch.works _ g h hi (valid hf.pos _) (bounded g.large hf) (by decide) (by decide) hc

def left (M : Mem w) : Series.Address := ⟨(M 82).val,(M 84).val,(M 85).val,(M 76).val⟩
def right (M : Mem w) : Series.Address := ⟨(M 82).val,(M 86).val,(M 87).val,(M 80).val⟩

theorem read (hw : 0 < w) (h76 : (M 76).val = i) (h80 : (M 80).val = j)
    (h82 : (M 82).val = Series.levelIndex f) (he : Batch.results M 84 (values N f)) :
    left M = Series.locate N (Series.opposite f) i ∧ right M = Series.locate N f j := by
  obtain ⟨h0,h1,h2,h3,_⟩ := he
  rw [left,right,h82,h76,h80,uintOfDecoded hw h0,uintOfDecoded hw h1,
    uintOfDecoded hw h2,uintOfDecoded hw h3,Series.locate,Series.locate,Peak.oppositeLevel]
  exact ⟨rfl,rfl⟩

def result (M : Mem w) : Series.Request :=
  ⟨(M 76).val,⟨decode (M 77),decode (M 78),decode (M 79)⟩,left M,right M⟩

theorem requestEq (hw : 0 < w) (h76 : (M 76).val = (Near.query N x r).atTerm)
    (h77 : Batch.results M 77 (fields (Near.query N x r).offset))
    (h80 : (M 80).val = r.last-(Near.query N x r).atTerm)
    (h82 : (M 82).val = Series.levelIndex (Near.query N x r).offset)
    (he : Batch.results M 84 (values N (Near.query N x r).offset)) :
    result M = Series.request N x (Level.denominator N) r := by
  obtain ⟨ha,hb⟩ := read hw h76 h80 h82 he
  obtain ⟨h0,h1,h2,_⟩ := h77
  rw [result,h76,h0,h1,h2,ha,hb]
  rfl

end Cells.Address
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
