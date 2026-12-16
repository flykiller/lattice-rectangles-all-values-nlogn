import FastPanelChartBound
import FastPrepDimension

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Calc CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World
variable {α β : Type} {W : World α} {U : World β} {q : β → α}
variable {u v : α → Digits.Code} {f : α → VecZ} {m n h p t r' y : α → ℕ}
variable {g B H : ℕ} {a : α → Cache}

open CyclicRow.Ram.Flow.Cells.Setup.Frame (arrLen tabLength)

def planeSize (n m d : ℕ) := arrLen n (arrLen m (arrLen d 5))
def bankSizeWords (N : ℕ) := arrLen (2*N+1) 2 + arrLen (grid N) 2 + 1
def space (N g : ℕ) := bankSizeWords N + planeSize (side N (fine N)) (cols N (fine N)) (shorter g) + 1

theorem chartLength (N t d : ℕ) (f : ℕ → ℕ → Bool → ℕ → VecZ) :
    (chart.pack (write N t d f)).length = planeSize (side N t) (cols N t) d := by
  apply tabLength (e := rows)
    (f := fun i ↦ Array.ofFn fun j : Fin (cols N t) ↦
      Array.ofFn fun k : Fin d ↦ Line.both fun b ↦ f i j b k)
  intro i
  apply tabLength (e := coefficients)
    (f := fun j ↦ Array.ofFn fun k : Fin d ↦ Line.both fun b ↦ f i j b k)
  intro j
  apply tabLength (e := pairCode) (f := fun k ↦ Line.both fun b ↦ f i j b k)
  exact fun _ ↦ rfl

theorem columnLength (n H : ℕ) (f : ℕ → Digits.Code) :
    (Codec.vecList.pack (Single.makeColumn n H f)).length = arrLen n 2 :=
  tabLength (e := Codec.vec) (f := fun i ↦ (f i).eval H) n (fun _ ↦ rfl)

theorem bankLength (N H : ℕ) : (Codec.points.pack (makeBank N H)).length = bankSizeWords N := by
  apply (Codec.pairLength Codec.vecList Codec.vecList _).trans
  simp only [makeBank,bankSizeWords,columnLength]

theorem length (N g H : ℕ) : (layout.pack (prepare N g H)).length = space N g := by
  apply (Codec.pairLength Codec.points chart _).trans
  simp only [prepare,layer,refineGrid,space,bankLength,chartLength]

end Rectangles.Analysis.Digits.Fast.Panel
