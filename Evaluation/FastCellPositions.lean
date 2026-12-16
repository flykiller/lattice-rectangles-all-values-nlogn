import FastCellStable

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N l r : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Positions
open Line Line.Fixed Level RegularCount

def inputs (l r : ℕ) (i : Bool) : ℤ := if i then r else l
def addr (i : Bool) : ℕ := if i then 121 else 120

def terms : List (Formula Bool) :=
  let v := Formula.input false
  let z := Formula.input true
  [Formula.less v z,Formula.less (v+1) z,v,v+1,Formula.clamp (z-1)]

def values (l r : ℕ) : List ℤ :=
  [if l < r then 1 else 0,if l+1 < r then 1 else 0,(l:ℤ),((l+1:ℕ):ℤ),((r-1:ℕ):ℤ)]

theorem evaluated (l r : ℕ) : terms.map (Formula.eval (inputs l r)) = values l r := by
  have ht : (l:ℤ)+1 < r ↔ l+1 < r := by omega
  simp [terms,inputs,values,ht]

theorem valid (l r : ℕ) : Batch.valid (inputs l r) terms := by
  simp [Batch.valid,terms]

theorem bounded (hl : l ≤ 2^precision N) (hr : r ≤ 2^precision N) (i : Bool) :
    Width.Small (1*precision N) (inputs l r i) := by
  rw [one_mul]
  cases i
  · exact scalarNat hl
  · exact scalarNat hr

def run := Batch.fragment addr 122 terms
def base := Batch.scale 1 terms + 3

theorem machine (g : Size N w a c) (h : Ready m N s M)
    (hl : l ≤ 2^precision N) (hr : r ≤ 2^precision N)
    (h120 : M 120 = (l:Word w)) (h121 : M 121 = (r:Word w)) (hc : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      Batch.results T 122 (values l r) ∧ Stable M T 122 (Batch.depth terms)) := by
  have hi : Inputs addr (inputs l r) 122 M := by
    intro i
    cases i <;> simp [addr,inputs,h120,h121]
  rw [← evaluated]
  exact Batch.works _ g h hi (valid l r) (bounded hl hr) (by decide) (by decide) hc

theorem flag (hw : 0 < w) {p : Prop} [Decidable p] {x : Word w}
    (h : decode x = if p then 1 else 0) : x.val = 0 ↔ ¬ p := by
  rw [stored hw h]
  by_cases hp : p
  · simp [hp,hw.ne']
  · simp [hp]

structure Correct (M : Mem w) (l r : ℕ) : Prop where
  none : (M 122).val = 0 ↔ r ≤ l
  single : (M 123).val = 0 ↔ r ≤ l+1
  first : (M 124).val = l
  second : (M 125).val = l+1
  last : (M 126).val = r-1

theorem read (hw : 0 < w) (h : Batch.results M 122 (values l r)) : Correct M l r := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := h
  exact ⟨(flag hw h0).trans not_lt,(flag hw h1).trans not_lt,uintOfDecoded hw h2,
    uintOfDecoded hw h3,uintOfDecoded hw h4⟩

theorem Correct.keep {T : Mem w} {k d : ℕ} (h : Correct M l r)
    (ht : Stable M T k d) (hk : 126 < k) : Correct T l r := by
  constructor
  · rw [ht.before (i:=122) (by decide) (by omega),h.none]
  · rw [ht.before (i:=123) (by decide) (by omega),h.single]
  · rw [ht.before (i:=124) (by decide) (by omega),h.first]
  · rw [ht.before (i:=125) (by decide) (by omega),h.second]
  · rw [ht.before (i:=126) (by decide) hk,h.last]

end Cells.Positions
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
