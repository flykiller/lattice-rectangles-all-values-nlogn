import FastReaderBounds
import FastBlockCaps
import FastPoleTables
import FastCyclicBudget
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

variable {α : Type}
theorem planeCap {f : α → ℕ} {a : α} (ha : f a = 0) (N : ℕ) (t : Build.Plane α) (p : VecZ) :
    f (Box.plane N t a p) ≤ square f t := sqGet ha t _ _

theorem directCap (N : ℕ) (T : Box.Store) (C : ChartZ) (h : Header) (z : Build.Key) :
    blockCap (Level.direct N T C h z).2 ≤ boxCap T := by
  let t := Box.page T h.shape
  let rows := Box.getKeys N t.pages z
  have hx : square pairCap rows ≤ pageCap t :=
    (planeCap (f:=square pairCap) (a:=#[]) rfl N _ z.2).trans
      (planeCap (f:=square (square pairCap)) (a:=#[]) rfl N _ z.1)
  have hy : pageCap t ≤ boxCap T :=
    sqGet (f:=pageCap) (a:=⟨#[],#[]⟩) rfl T _ _
  refine le_trans ?_ (hx.trans hy)
  change blockCap (Box.fetch C.s.A rows h.address.code) ≤ _
  unfold Box.fetch
  dsimp only
  split
  · exact (le_max_right _ _).trans (sqGet (f:=pairCap) (a:=(Box.empty,Box.empty)) rfl rows _ _)
  · exact (le_max_left _ _).trans (sqGet (f:=pairCap) (a:=(Box.empty,Box.empty)) rfl rows _ _)

theorem readCap (u : Box.Block) (h : Nodal.Address) (i : ℕ) :
    mag (readEnds h u i).data ≤ blockCap u + blockCap u :=
  (subVec _ _).trans (Nat.add_le_add (sqGet (f:=mag) (a:=(0,0)) rfl u.sums i h.stop)
    (sqGet (f:=mag) (a:=(0,0)) rfl u.sums i h.first))
