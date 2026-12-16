import FastIndexPath
import FastIndexSearch
import FastChartSlots

namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Transfer
def header (N : ℕ) (T : Box.Store) (c : ChartZ) : Header :=
  let z := (Nat.clog 2 c.s.A,Nat.clog 2 c.s.B)
  ⟨z,(Box.locate N T c.s z ((0,0),(0,0))).1⟩

def prepare (N : ℕ) (T : Box.Store) (s m l r : ℕ) :=
  let c := Strip.chart N s m l r
  if Strip.flat c then Plan.flat (Strip.tips N s m l r c)
  else Plan.box c (header N T c) (header N T (transposeZ c))

def index (N d D : ℕ) (T : Box.Store) : Index :=
  Array.ofFn fun i : Fin (N.sqrt/d) =>
    let e := (i.val+1)*d
    Array.ofFn fun j : Fin (slots N d) =>
      prepare N T (rep N (localSize N d) j.val) (localSize N d) (e/D*D) e

def precompute (N : ℕ) (T : Box.Store) : Indices :=
  ⟨index N (width N 4) 0 T,index N (width N 3) (width N 4) T,
   index N (width N 2) (width N 3) T⟩

def make (N : ℕ) (T : Box.Store) (L : Layers) (cache : Cache) : PreparedZ :=
  ⟨T,precompute N T,L,cache⟩

end Rectangles.Analysis.Digits.Fast.Level
