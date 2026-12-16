import FastIntervalQuery
namespace Rectangles.Analysis.Digits.Fast.Batch
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Transfer
variable {d : ℕ}


structure Request where
  s : ℕ
  l : ℕ
  r : ℕ

abbrev Requests (d : ℕ) := Fin d → Request
abbrev Inputs := Interp.Input × Interp.Input
abbrev Rotated := Interp.Output × Interp.Output
abbrev Terms := Single.Output × Single.Output
abbrev Sides := Parts.Side × Parts.Side

def peak (d : ℕ) (f : Fin d → ℕ) := (List.ofFn f).foldr max 0

theorem peakBound (f : Fin d → ℕ) (i : Fin d) : f i ≤ peak d f := by
  have h (l : List ℕ) (hx : f i ∈ l) : f i ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at hx
    | cons x l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with he|hl
      · exact he.le.trans (le_max_left _ _)
      · exact (ih hl).trans (le_max_right _ _)
  exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

def tab {α : Type} (d : ℕ) (f : Fin d → α) := Vector.ofFn f
def atIdx {α : Type} (v : Vector α d) (i : Fin d) := v[i.val]

theorem tabEq {α : Type} (f : Fin d → α) (i : Fin d) : atIdx (tab d f) i = f i := by
  simp [tab,atIdx]

-- The input vector has already been materialized before its maximum is read.
def collect (d n q N : ℕ) (p : Bool) (t : PreparedZ) (T : RowTables) (r : Requests d) :=
  tab d fun i => (sampleInterval N (r i).s q n p t T (r i).l (r i).r).data

def rotate (d n N b c : ℕ) (h : Fin n → Fin orders) (p : Bool)
    (r : Requests d) (v : Vector Inputs d) : Vector Rotated d :=
  let m := peak d fun i => Interp.limit n h N p (atIdx v i)
  let a := c + extra m
  let T := Interp.prepare n N a
  tab d fun i => Interp.runWith n h N (r i).s a b c p T (atIdx v i)

def singles (d N c : ℕ) (w p : Bool) (r : Requests d) (v : Vector Rotated d) : Vector Terms d :=
  let m := peak d fun i => Single.indexBound (atIdx v i)
  let T := Single.build N m (Single.needed N (Single.bits m c))
  tab d fun i => Single.applyBoth N (r i).s m c w p T (atIdx v i)

def rows (d n N j b c h : ℕ) (w p : Bool) (u : Fin n → VecZ) (r : Requests d)
    (v : Vector Terms d) : Vector Sides d :=
  let m := Interp.mass n u
  let M := peak d fun i => Parts.budget n N (r i).s m p (atIdx v i)
  let T := Regular.build n N (c + extra M) h u
  tab d fun i => Parts.runWith n N (r i).s j (r i).l (r i).r b w p T (atIdx v i)

def finish (d n q N b c h : ℕ) (w p : Bool) (u : Fin n → VecZ) (r : Requests d)
    (v : Vector Sides d) : Vector Fraction d :=
  let m := Interp.mass n u
  let M := peak d fun i => Fields.budget n q N (r i).s m w p (atIdx v i)
  let T := Fields.build n N (c + extra M) h u
  tab d fun i => Fields.runWith n q N (r i).s b w p T (atIdx v i)

def run (d n q N c j rowBits leafBits regBits boxBits : ℕ) (h : Fin n → Fin orders)
    (w p : Bool) (t : PreparedZ) (T : RowTables) (u : Fin n → VecZ) (r : Requests d) :=
  let v := collect d n q N p t T r
  let y := rotate d n N rowBits (c+1) h p r v
  let z := singles d N c w p r y
  let a := rows d n N j leafBits c regBits w p u r z
  finish d n q N boxBits c regBits w p u r a

end Rectangles.Analysis.Digits.Fast.Batch
