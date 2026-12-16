import LocalStore
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N s m l r : ℕ}

def localPair (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (localStore N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (localStore N s f p) (max 1 (j-K)) ((j-1)/2))

def localLayer (N s : ℕ) (w : Bool) := ∑ j ∈ Safe.keys N s, localPair N s w j

def localInput (N : ℕ) (s : ℕ) := pack (localLayer N s false) (localLayer N s true)

theorem localInterval (hN : 2 ≤ N) (hs : s < grid N) (w p : Bool) (l : ℕ) (hr : r ≤ N.sqrt) :
    interval (balanced N) (localStore N s w p) l r =
    interval (balanced N) (terminalStore N s w p) l r := by
  unfold interval
  split
  · rw [localPrefix hN hs w p hr,localPrefix hN hs w p (show l-1 ≤ N.sqrt by omega)]
  · rfl

theorem localLayerEq (hN : 2 ≤ N) (hs : s < grid N) (w : Bool) :
    localLayer N s w = terminalLayer N s w := by
  apply sum_congr rfl
  intro j hj
  have hj' : j < 2*N.sqrt := (mem_Ico.mp (mem_filter.mp hj).1).2
  unfold localPair terminalPair
  dsimp only
  congr 1
  · funext f p
    split
    · exact localInterval hN hs f p _ (by omega)
    · rfl
  · funext f p
    exact localInterval hN hs f p _ (by omega)

def localCount (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (localInput N)) n
  else routedCount N n

theorem localCountCorrect {n : ℕ} (hn : n ≤ N) :
    localCount N n = ((rectangles n).card : ℤ) := by
  unfold localCount
  split
  · rename_i h
    have hN : 2 ≤ N := by omega
    refine fastCertificate hN _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) ?_ hn
    intro s hs
    have he : localInput N s = routedInput N s := by
      rw [localInput,routedInput,localLayerEq hN hs,localLayerEq hN hs,
        terminalLayerEq h,terminalLayerEq h]
    rw [he]
    exact routedInputBound hN s
  · exact routedCountCorrect hn

end Rectangles.Analysis.Line
