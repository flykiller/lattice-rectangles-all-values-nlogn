import FastReadRoute

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Route
open Calc Line.Fixed
variable {N s l r e d : α → ℕ} {u : α → Cache}

theorem cacheAt (g : Grid W.env N s) (h : Codec.cache.view W u) (t : Num W.env l) :
    Codec.leaf.view W (fun x ↦ (Level.leaf (N x) (s x) (l x) (u x)).data) := by
  have a := g.horizontal (g.sample.val.mul t.val) (Num.const 1)
  have b := g.vertical t
  have c := g.horizontal g.sample.val g.width
  have i := (a.add ((Num.const 8193).mul (g.radius.pow 3)).val).toNat
  have j := (b.add (Z.const 16385)).toNat
  have k := (c.add ((Num.const 16385).mul (g.radius.pow 5)).val).toNat
  have r := Codec.two (d:=Codec.leaf.array Codec.blank) (a:=#[]) h i j #[]
  exact Codec.atIndex r k Codec.blank

def tail (N s e k : ℕ) (u : Cache) :=
  let z := Level.floorBlock (Level.width N 2) e
  (Level.slice (Level.leaf N s z u).data (e-z) k).data

theorem leafAt (g : Grid W.env N s) (h : Codec.cache.view W u) (i : Num W.env e) (k : ℕ) :
    let a := fun x ↦ tail (N x) (s x) (e x) k (u x)
    Codec.tips.view W (fun x ↦ (a x).tips) ∧ SliceData W.env k a :=
  Codec.sliceData (cacheAt g h (g.block i)) (i.sub (g.block i)) k

theorem leaves (g : Grid W.env N s) (h : Codec.cache.view W u) (a : Num W.env l)
    (b : Num W.env r) (k : ℕ) :
    let take := fun e x ↦ tail (N x) (s x) (e x) k (u x)
    Test W (fun x ↦ l x ≤ r x) ∧
    (Codec.tips.view W (fun x ↦ (take r x).tips) ∧ SliceData W.env k (take r)) ∧
    (Codec.tips.view W (fun x ↦ (take (fun y ↦ l y-1) x).tips) ∧
      SliceData W.env k (take (fun y ↦ l y-1))) :=
  ⟨le a b,leafAt g h b k,leafAt g h (a.sub (Num.const 1)) k⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
