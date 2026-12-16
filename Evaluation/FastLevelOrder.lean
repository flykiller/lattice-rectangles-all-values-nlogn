import FastPoleTables
import FastLevelPaths
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

open _root_.Rectangles.Analysis.Tree
attribute [local irreducible] proper leafJob
variable {e : ℕ}

noncomputable def side (N s e : ℕ) (v : Option Pieces) :=
  (emit Build.Q Build.D (narrow N e Nodal.orders (finish N s v).data).data).data

theorem sideProper (hn : 2^32 ≤ N) (hs : s < grid N) (he : e ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    orderly N s e (side N s e (readPrefix N s (model N b R w p) e).data) := by
  let L := balanced N
  let t := (model N b R w p).layers
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  have hu := accessProper hn hs L.topPos le_rfl ((startLe L.top e).trans he) (hd _)
    (spanRoot N) t.high
  have hv := accessProper hn hs L.midPos h2 ((startLe L.mid e).trans he) (hd _)
    (spanChild L.topPos (Line.levels N).2.1) t.mid
  have hx := accessProper hn hs L.pos (h1.trans h2) ((startLe L.leaf e).trans he) (hd _)
    (spanChild L.midPos (Line.levels N).2.2.1) t.low
  rw [readPrefix]
  split
  · simp only [side,finish,narrow,emit,orderly]
  · simp only [side,finish,narrow,emit,orderly]
    exact And.intro hu (And.intro hv (And.intro hx (leafProper hn he s w)))

theorem intervalProper (hn : 2^32 ≤ N) (hs : s < grid N) (l r : ℕ) (hr : r ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    let a := model N b R w p
    let v := readInterval N s Build.Q Build.D a l r
    orderly N s r v.data.1 ∧ orderly N s (l-1) v.data.2 := by
  intro a v
  simp only [v,readInterval,withLeaves,extractRange]
  rw [query]
  split
  · exact ⟨sideProper hn hs hr b w p R,sideProper hn hs (show l-1 ≤ N.sqrt by omega) b w p R⟩
  · simp only [finish,narrow,emit,orderly,and_self]

end Rectangles.Analysis.Digits.Fast.Level
