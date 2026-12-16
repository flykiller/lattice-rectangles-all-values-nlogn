import FastCellPole

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x n : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Near
open Line Line.Fixed Level RegularCount Series
open TransferWidth (Fr Scalar)
variable {r : Row} {f : Fraction}

inductive Arg where
  | last | real | imag | den

def addr : Arg → ℕ
  | .last => 70
  | .real => 73
  | .imag => 74
  | .den => 75

def inputs (f : Fraction) (n : ℕ) : Arg → ℤ
  | .last => n
  | .real => f.re
  | .imag => f.im
  | .den => f.den

theorem bounded (hf : Fr (50*precision N) f) (hn : n ≤ N.sqrt) (j : Arg) :
    Width.Small (50*precision N) (inputs f n j) := by
  cases j with
  | last => exact scalarNat (hn.trans (sqrtFits (by omega)))
  | real => exact hf.re
  | imag => exact hf.im
  | den => exact hf.den

theorem load (hw : 0 < w) (h70 : decode (M 70) = (n:ℤ))
    (hf : Batch.results M 73 (fields f)) : Inputs addr (inputs f n) 76 M := by
  obtain ⟨h0,h1,h2,_⟩ := hf
  intro j
  cases j <;> simp only [addr,inputs,stored hw h0,stored hw h1,stored hw h2,
    stored hw h70] <;> decide

def terms : List (Formula Arg) :=
  let n := Formula.input Arg.last
  let x := Formula.input Arg.real
  let y := Formula.input Arg.imag
  let z := Formula.input Arg.den
  let k := Formula.smaller n (Formula.clamp (Formula.round (0-x) z))
  [k,x+z*k,y,z,n-k]

def values (f : Fraction) (n : ℕ) : List ℤ :=
  let k := Series.closest f n
  let z := Series.move f k
  [(k:ℤ),z.re,z.im,z.den,((n-k:ℕ):ℤ)]

theorem evaluated (f : Fraction) (n : ℕ) :
    terms.map (Formula.eval (inputs f n)) = values f n := by
  have hk : Series.closest f n ≤ n := min_le_left _ _
  simp only [values,Int.natCast_sub hk]
  simp [terms,inputs,Series.move,Series.closest]

theorem valid (hp : 0 < f.den) (n : ℕ) : Batch.valid (inputs f n) terms := by
  simp [Batch.valid,terms,inputs,hp]

def run := Batch.fragment addr 76 terms
def base := Batch.scale 50 terms + 3

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr (inputs f n) 76 M) (hf : Fr (50*precision N) f)
    (hn : n ≤ N.sqrt) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 76 (values f n) ∧ Stable M T 76 (Batch.depth terms)) := by
  rw [← evaluated]
  exact Batch.works _ g h hi (valid hf.pos _) (bounded hf hn) (by decide) (by decide) hc

def query (N x : ℕ) (r : Row) := Series.request N x (denominator N) r

theorem moved (hb : Pole.Bounds N x r) : Fr (54*precision N) (query N x r).offset :=
  (poleOffset hb.geometry hb.good.2.2.1 hb.step).up (by omega)

theorem read (hw : 0 < w) (he : Batch.results M 76 (values (Pole.ratioAt N x r) r.last)) :
    let q := query N x r
    (M 76).val = q.atTerm ∧ Batch.results M 77 (fields q.offset) ∧
      (M 80).val = r.last-q.atTerm := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := he
  exact ⟨uintOfDecoded hw h0,⟨h1,h2,h3,True.intro⟩,uintOfDecoded hw h4⟩

end Cells.Near
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
