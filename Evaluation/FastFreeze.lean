import FastScheduleCap
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue Tensor
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {N d e n L A B H : ℕ}

-- Only the integer buffer is available to the reader. The closure for
-- arbitrary precision is discarded before visiting any unit of d.
def Block.freeze (v : Block d) (H : ℕ) : U d → Code :=
  let m := v.bound
  let data := v.value
  fun u => ⟨m,fun b => shrink (2^(H-b)) (data u)⟩

def frozenOps (bank : Array Op) (row : Row) (c : Array (Array Code)) (d H : ℕ) : U d → Code :=
  let fs := (factors d).map (fun e => ((bank.getD e zeroOp).run row c d H).freeze H)
  fun u => add row.head (combine fs fun f => f u)

def matchesAt (L : ℕ) (x y : Code) :=
  x.bound = y.bound ∧ ∀ b ≤ L, x.eval b = y.eval b

theorem frozenEq (hd : d ∈ Ico 1 (4*N.sqrt)) (r : Row) (c : Array (Array Code)) (u : U d)
    (hh : L+3+extra (factors d).length+2 ≤ H) :
    matchesAt L (frozenOps (ops N) r c d H u) (schedule r c d H u) := by
  rw [← useOpsEq hd]
  simp only [frozenOps,useOps,matchesAt,add,combine,List.map_map,Function.comp_def,List.length_map]
  refine ⟨rfl,fun b hb => ?_⟩
  have h : b+3+extra (factors d).length+2 ≤ H := by omega
  simp only [Block.freeze,Block.get,Cached.stored,ite_eq_left h]

def readBits (N : ℕ) := Memo.floorBits N + 22*(precision N+3)+28

theorem reserve (hd : d ∈ Ico 1 (4*N.sqrt)) :
    readBits N+3+extra (factors d).length+2 ≤ batchBits N := by
  have := (countCap hd).extraBound
  unfold readBits batchBits
  omega

theorem packedEq {x y x' y' : Code}
    (hx : matchesAt (readBits N) x' x) (hy : matchesAt (readBits N) y' y)
    (ha : Cap x.bound (11*(precision N+3)+3)) (hb : Cap y.bound (11*(precision N+3)+3))
    (q k : ℕ) :
    (mul (packed x' y') (Digits.phase q k)).eval (Memo.floorBits N) =
      (mul (packed x y) (Digits.phase q k)).eval (Memo.floorBits N) := by
  let R := Memo.floorBits N + extra (x.bound+y.bound*1+1+1)
  have he := (((ha.plus (hb.times capOne)).plus capOne).plus capOne).extraBound
  have hf := ((hb.plus capOne).plus capOne).extraBound
  have h : R+3+extra (y.bound+1+1) ≤ readBits N := by
    unfold R readBits
    omega
  have h' : R+3 ≤ readBits N := by omega
  have h1 := hx.2 _ h'
  have h2 := hy.2 _ h
  unfold R at h1 h2
  simp only [mul,packed,add,imag,Digits.phase,hx.1,hy.1,h1,h2]

end Rectangles.Analysis.Digits.Fast.Machine
