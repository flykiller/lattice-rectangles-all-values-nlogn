import FastLevelSample
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}


def centerWork : RowOutput → ℕ
  | .row _ v => v.centerOps
  | _ => 0

def sideWork : Option (Bundle × RowsOut) → ℕ
  | none => 0
  | some (_,v) => centerWork v.high + centerWork v.mid + centerWork v.low + centerWork v.tail

theorem centerWorkBound (N s d : ℕ) (p : Bool) (T : RowTables) (z : Job) :
    centerWork (execute N s d p T z).data ≤ 61 := by
  cases z with
  | empty | one => exact Nat.zero_le _
  | row r => exact le_of_eq (centerOpsEq N s (denominator N) r p d T)

theorem sideWorkBound (N s d e : ℕ) (p : Bool) (T : RowTables) (z : Option Bundle) :
    sideWork (serve N s d e p T z).data ≤ 244 := by
  cases z with
  | none => exact Nat.zero_le _
  | some v =>
    have h := centerWorkBound N s d p T
    simp only [serve,sideWork]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (h _)

theorem centerWorkInterval (N s q d : ℕ) (p : Bool) (a : PreparedZ) (T : RowTables) (l r : ℕ) :
    let v := sampleInterval N s q d p a T l r
    sideWork v.data.1 + sideWork v.data.2 ≤ 488 := by
  simp only [sampleInterval]
  exact Nat.add_le_add (sideWorkBound ..) (sideWorkBound ..)

-- The seed cost counts arctangent iterations only, and is shared by all requests.
-- The arithmetic counter covers the two nearest terms after locating the index.
theorem preparedSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) (c : ℕ) :
    let a := model N b R w p
    let T := standardRows N (denominator N) c
    let v := sampleInterval N s Build.Q Build.D p a T l r
    let k := coeffBits N+2
    (Center.setup N (denominator N) c).2 ≤ 2*(c+4*precision N+34) ∧
    sideWork v.data.1 + sideWork v.data.2 ≤ 488 ∧
    v.reads ≤ sampleCap Build.Q Build.D ∧
    ‖(servedValue N s k r c w p v.data.1 - servedValue N s k (l-1) c w p v.data.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s + 192*stepSize c := by
  intro a T v k
  exact ⟨Center.arcBound N c,centerWorkInterval N s Build.Q Build.D p a T l r,
    sampleSpec hn hs hR l r hr w p c⟩

end Rectangles.Analysis.Digits.Fast.Level
