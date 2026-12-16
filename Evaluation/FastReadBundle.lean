import FastReadSection
import FastReadTails
import FastLayerFit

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
open Calc Level
variable {N s e : α → ℕ} {u : α → PreparedZ}

def bundle (N s k q e : ℕ) (u : PreparedZ) : Bundle :=
  let h := width N 4
  let m := width N 3
  let l := width N 2
  ⟨stage N s k q h 0 (floorBlock h e) u.boxes u.plans.high u.layers.high,
   stage N s k q m h (floorBlock m e) u.boxes u.plans.mid u.layers.mid,
   stage N s k q l m (floorBlock l e) u.boxes u.plans.low u.layers.low,
   tail N s e k u.tails⟩

structure BundleView (W : World α) (k q : ℕ) (v : α → Bundle) : Prop where
  high : Section W k q (fun x ↦ (v x).high)
  mid : Section W k q (fun x ↦ (v x).mid)
  low : Section W k q (fun x ↦ (v x).low)
  tips : Codec.tips.view W (fun x ↦ (v x).tail.tips)
  vals : SliceData W.env k (fun x ↦ (v x).tail)

def ShortLayers (u : Layers) := ShortBank u.high ∧ ShortBank u.mid ∧ ShortBank u.low

theorem shortOfFits {L : ℕ} {a : Layers} (h : RegularCount.layersFit L a) : ShortLayers a :=
  ⟨fun i j ↦ (h.1 i j).2,fun i j ↦ (h.2.1 i j).2,fun i j ↦ (h.2.2 i j).2⟩

theorem bundleView (g : Codec.Sizes W N s) (t : Codec.LevelView W u)
    (h : ∀ x, ShortLayers (u x).layers) (i : Num W.env e) (k q : ℕ) :
    BundleView W k q (fun x ↦ bundle (N x) (s x) k q (e x) (u x)) := by
  obtain ⟨ht,hv⟩ := leafAt g.grid t.leaf i k
  refine ⟨?_,?_,?_,ht,hv⟩
  · exact stageView (A:=fun x ↦ (u x).plans.high) (T:=fun x ↦ (u x).layers.high)
      g t.boxes t.plans.1 t.coeff.1 (fun x ↦ (h x).1) g.high (Num.const 0) (floor g.high i) k q
  · exact stageView (A:=fun x ↦ (u x).plans.mid) (T:=fun x ↦ (u x).layers.mid)
      g t.boxes t.plans.2.1 t.coeff.2.1 (fun x ↦ (h x).2.1) g.mid g.high (floor g.mid i) k q
  · exact stageView (A:=fun x ↦ (u x).plans.low) (T:=fun x ↦ (u x).layers.low)
      g t.boxes t.plans.2.2 t.coeff.2.2 (fun x ↦ (h x).2.2)
      g.grid.width g.mid (floor g.grid.width i) k q

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
