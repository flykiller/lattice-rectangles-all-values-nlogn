import FastLedgerResult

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
namespace Spectrum
open Line.ZTransform

structure Job where
  bits : ℕ
  period : ℕ
  roots : Array VecZ
  input : Array VecZ
  depth : ℕ

namespace Job
variable {r : Job} {s' : ℕ}

def length (r : Job) := 2^r.depth
def stride (r : Job) (j : ℕ) := 2^(r.depth-j)
def branch (r : Job) (j a s : ℕ) :=
  (ZTransform.build (2^r.bits) r.period r.roots r.input j a s).data

def cell (r : Job) (j i : ℕ) :=
  let q := r.stride j
  load (r.branch j (i%q) q) (i/q)

def level (r : Job) (j : ℕ) := Array.ofFn fun i : Fin r.length ↦ r.cell j i.val
def output (r : Job) := r.branch r.depth 0 1

theorem size (r : Job) (j a s : ℕ) : (r.branch j a s).size = 2^j :=
  (charges ..).1

theorem count (r : Job) (j : ℕ) : (r.level j).size = r.length := Array.size_ofFn

theorem stridePos (r : Job) (j : ℕ) : 0 < r.stride j := by unfold stride;positivity

theorem lengthAt (hj : j ≤ r.depth) : r.length = 2^j*r.stride j := by
  rw [length,stride,← pow_add,Nat.add_sub_of_le hj]

theorem half (hj : j < r.depth) : r.stride j = r.stride (j+1)*2 := by
  rw [stride,stride,← pow_succ,show r.depth-(j+1)+1 = r.depth-j by omega]

theorem read (hi : i < r.length) (j : ℕ) : load (r.level j) i = r.cell j i :=
  loadFn _ hi

theorem initial (hi : i < r.length) : load (r.level 0) i = load r.input i := by
  rw [read hi,cell]
  have hs : r.stride 0 = r.length := rfl
  simp only [hs,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi]
  rfl

theorem locate (hj : j ≤ r.depth) (ha : a < r.stride j) (hk : k < 2^j) :
    load (r.level j) (a+r.stride j*k) = load (r.branch j a (r.stride j)) k := by
  have hp := r.stridePos j
  have hi : a+r.stride j*k < r.length := by
    rw [lengthAt hj,Nat.mul_comm (2^j)]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hk)
    rw [Nat.mul_succ];omega
  rw [read hi,cell]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt ha,zero_add]

theorem final (r : Job) : r.level r.depth = r.output := by
  have he : r.stride r.depth = 1 := by rw [stride,Nat.sub_self,pow_zero]
  apply Array.ext
  · rw [count,output,size];rfl
  · intro i hi hu
    have hu' := read (hi.trans_eq (count ..)) r.depth
    simp only [cell,he,Nat.mod_one,Nat.div_one] at hu'
    change load (r.level r.depth) i = load r.output i at hu'
    rwa [load,load,Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hu,Option.getD_some,
      Option.getD_some] at hu'

end Job
end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
