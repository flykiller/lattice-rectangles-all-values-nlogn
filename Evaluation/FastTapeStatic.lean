import FastTapeCoord
import FastTapeDecide
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

def circuit := test (threshold 0 0 0 0 0 0 0) 32 33
def cutoff := closed circuit
set_option maxHeartbeats 4500000 in
theorem uniform (n N a i j k t : ℕ) :
    test (threshold n N a i j k t) 32 33 = circuit := by
  simp only [circuit,test,threshold,normF,realF,imagF,cosF,sinF,integer,plus,times,diff,flip,lit,unit,rot,joinForm]

theorem levelOK (n N a i j k t : ℕ) : (threshold n N a i j k t).level ≤ 32 := by
  simp only [threshold,normF,realF,imagF,cosF,sinF,integer,plus,times,diff,flip,lit,unit,rot,joinForm]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem staticBounds : circuit.room = 116 ∧ circuit.len+1 = 12990 ∧ circuit.time 1+1 = 29195 := by
  decide +kernel

def tape (n N a i j k t : ℕ) := args (threshold n N a i j k t) n
theorem tapeSize {t : ℕ} (ht : t < n) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt) :
    (tape n N a i j k t).length = 83 := by
  unfold tape args
  rw [(thresholdOK ht ha hi hj hk).size]
  simp only [threshold,normF,realF,imagF,cosF,sinF,integer,plus,times,diff,flip,lit,unit,rot,joinForm]

def place (M : Mem w) (xs : List ℕ) (j : ℕ) : Word w :=
  if j < 33 then M j else match xs[j-33]? with
  | none => M j
  | some v => (v:Word w)

theorem placed (M : Mem w) (xs : List ℕ) : Loaded (place M xs) 33 xs := by
  intro j v hj
  simp only [place,ite_eq_right (show ¬33+j < 33 by omega),Nat.add_sub_cancel_left,hj]

