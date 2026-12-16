import FastReaderCore
import FastTransferError
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

-- Only the last row is needed when producing the next one.
-- The old row stays in the output table for arbitrary future queries.
def loop (f : ℕ → RowZ → RowZ) : ℕ → ℕ → BankZ → BankZ
  | 0,_,out => out
  | n+1,i,out =>
    let next := f i (out.getD i #[])
    loop f n (i+1) (out.push next)

def fill (f : ℕ → RowZ → RowZ) (n : ℕ) := loop f n 0 #[#[]]

theorem loopEq (f : ℕ → RowZ → RowZ) (n i : ℕ) :
    loop f n i (Line.scan #[] f i) = Line.scan #[] f (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [loop,← Line.scan,ih,Nat.add_right_comm i 1 n]
    rfl

theorem fillEq (f : ℕ → RowZ → RowZ) (n : ℕ) : fill f n = Line.scan #[] f n := by
  simpa only [Nat.zero_add] using! loopEq f n 0

def stage (A : ℕ → Weights) (b k N d D : ℕ) (w p : Bool) (R : ReadZ)
    (C : ChildZ) : BankZ :=
  fill (roll A b k N d D (localSize N d) w p R C) (N.sqrt/d)

noncomputable def restore (k : ℕ) (T : BankZ) : Line.Rows :=
  T.map fun row => row.map (Transfer.decode k)

theorem atRow (k : ℕ) (T : BankZ) (i : ℕ) :
    (restore k T).getD i #[] = (T.getD i #[]).map (Transfer.decode k) := by
  simp only [restore,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases T[i]? <;> simp

theorem stageEq (b N d D : ℕ) (w p : Bool) (R : ReadZ) (C : ChildZ) :
    let k := coeffBits N+2
    restore k (stage line b k N d D w p R C) =
      nodeTable N d D (localScale N d) w p (reader b R) (view k C) := by
  intro k
  rw [stage,fillEq,nodeTable]
  generalize N.sqrt / d = n
  induction n with
  | zero => simp [restore,Line.scan]
  | succ n ih =>
    rw [Line.scan,Line.scan,← ih,atRow]
    unfold restore
    rw [Array.map_push]
    exact congrArg (Array.push _) (rollEq b N d D (localSize N d) w p R C n _)

end Rectangles.Analysis.Digits.Fast.Level
