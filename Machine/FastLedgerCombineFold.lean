import FastLedgerCombineOther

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

def suffixList (k j : ℕ) := (CRT.bases k).drop (arity k-j)
def store (k a b : ℕ) := Counter.encode (k+2) a b
def state (k i j : ℕ) := store k (size k (suffixList k j)) (rank k i (suffixList k j))
def cell (k i p : ℕ) (s : ℕ) :=
  store k (radixAt k p * (s / (k+2)))
    (mix (radixAt k p) (s / (k+2)) (digit k i p) (s % (k+2)))

theorem small (k i j : ℕ) :
    size k (suffixList k j) < k+2 ∧ rank k i (suffixList k j) < k+2 :=
  ⟨Nat.lt_succ_of_le (dropped ..), Nat.lt_succ_of_le ((rankLe ..).trans (dropped ..))⟩

theorem upper (k i j : ℕ) : state k i j < (k+2)*(k+2) := by
  obtain ⟨hh,hj⟩ := small k i j
  have he := Nat.mul_le_mul_left (k+2) hh
  rw [Nat.mul_succ] at he
  unfold state store Counter.encode
  omega

theorem zero (k i : ℕ) : state k i 0 = k+2 := by
  rw [state,suffixList,Nat.sub_zero,arity,List.drop_length,rank,store,Counter.encode]
  exact Nat.mul_one _

theorem unpack (k i j : ℕ) :
    state k i j / (k+2) = size k (suffixList k j) ∧
    state k i j % (k+2) = rank k i (suffixList k j) := Counter.unpack (small k i j).2

theorem last (k i : ℕ) :
    state k i (arity k) / (k+2) = count k ∧ state k i (arity k) % (k+2) = index k i := by
  rw [(unpack ..).1,(unpack ..).2,suffixList,Nat.sub_self,List.drop_zero]
  exact ⟨rfl,rfl⟩

theorem valid (hj : j < arity k) : arity k-(j+1) < arity k := by omega

theorem step (hj : j < arity k) (i : ℕ) :
    state k i (j+1) =
      cell k i ((CRT.bases k)[arity k-(j+1)]'(valid hj)) (state k i j) := by
  have hs : suffixList k (j+1) =
      (CRT.bases k)[arity k-(j+1)]'(valid hj) :: suffixList k j := by
    rw [suffixList,List.drop_eq_getElem_cons (valid hj : arity k-(j+1) < (CRT.bases k).length),
      show arity k-(j+1)+1=arity k-j by omega]
    rfl
  rw [cell,(unpack ..).1,(unpack ..).2,state,hs,sizeStep,rank]

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
