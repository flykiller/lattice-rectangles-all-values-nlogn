import FastCellHelpers
import FastSinglePoint

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x i c : ℕ} {T : Mem w}

namespace Cells.SingleRead
open Line Line.Fixed Level RegularCount

inductive Arg where
  | sample | point | mesh

def addr : Arg → ℕ
  | .sample => 9
  | .point => 59
  | .mesh => 48

def inputs (N x i : ℕ) : Arg → ℤ
  | .sample => x
  | .point => i
  | .mesh => denominator N

def indices : List (Formula Arg) :=
  let i : Formula Arg := .input .point
  let m : Formula Arg := .input .mesh
  let f := (Formula.input Arg.sample)*i
  [i,f-m*Formula.quot f m,i+1]

theorem evaluated (N x i : ℕ) :
    indices.map (Formula.eval (inputs N x i)) =
      [(i:ℤ),((x*i%denominator N:ℕ):ℤ),((i+1:ℕ):ℤ)] := by
  simp only [indices,List.map_cons,List.map_nil,Formula.evalPlus,Formula.evalOne,
    Formula.evalTimes,Formula.evalMinus,Formula.evalQuot,Formula.evalInput,inputs]
  rw [← Int.natCast_mul,← Int.emod_def,Int.natCast_emod,Int.natCast_add,Int.natCast_one]

theorem valid (N x i : ℕ) : Batch.valid (inputs N x i) indices := by
  simp [indices,Batch.valid,inputs]
  unfold denominator
  positivity

theorem bounded (hn : 2^32 ≤ N) (hx : x < grid N) (hi : i ≤ N.sqrt) (j : Arg) :
    Width.Small (2*precision N) (inputs N x i j) := by
  have g : CoordData (2*precision N) N x := { largeGrid hn with sample := hx }
  cases j with
  | sample => exact g.index
  | point => exact scalarNat (hi.trans g.root)
  | mesh => exact g.den

def base := Batch.scale 2 indices + 3

theorem machine (hc : base ≤ c) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → ∀ m x i, x < grid N → i ≤ N.sqrt →
    ∀ (s : Bank (a*precision N)) (M : Mem (a*precision N)),
      Ready m N s M → M 9 = (x:Word _) → M 59 = (i:Word _) →
      M 48 = (denominator N:Word _) →
      Batch.Executed (Batch.code addr a c 60 indices) (Batch.charge addr a c 60 indices + 1)
        m N 60 (Batch.depth indices) s M [(i:ℤ),((x*i%denominator N:ℕ):ℤ),((i+1:ℕ):ℤ)] := by
  obtain ⟨B,hb⟩ := Batch.uniform indices addr (by decide : 9 ≤ 60) (by decide)
    (show Batch.scale 2 indices + 3 ≤ c from hc)
  refine ⟨B,?_⟩
  intro a ha
  obtain ⟨hd,hb'⟩ := hb a ha
  refine ⟨hd,?_⟩
  intro N hn m x i hx hi s M ht h9 h59 h48
  have hv : Inputs addr (inputs N x i) 60 M := by
    intro j
    cases j <;> simp only [addr,inputs,Int.cast_natCast,h9,h59,h48] <;> decide
  rw [← evaluated]
  exact hb' N hn m s M ht _ hv (valid N x i) (bounded hn hx hi)

theorem read (hw : 0 < w)
    (h : Batch.results T 60 [(i:ℤ),((x*i%denominator N:ℕ):ℤ),((i+1:ℕ):ℤ)]) :
    (∀ H A, Single.readPoint N x H i A =
      Line.ZTransform.shrink (2^(extra 3+(H+extra 3)))
        (times (A.magnitudes.getD (T 60).val 0) (A.rotations.getD (T 61).val 0))) ∧
    ∀ P d, (Level.powerAt P i d).data = (P.getD d #[]).getD (T 62).val 0 := by
  obtain ⟨h0,h1,h2,_⟩ := h
  have hi : (T 60).val = i := uintOfDecoded hw h0
  have hj : (T 61).val = x*i%denominator N := uintOfDecoded hw h1
  have hk : (T 62).val = i+1 := uintOfDecoded hw h2
  rw [hi,hj,hk]
  exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

end Cells.SingleRead

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
