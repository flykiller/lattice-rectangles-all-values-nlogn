import FastOnlineState
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

noncomputable def standard (N c : ℕ) (w p : Bool) (A : PreparedZ) (T : RowTables) :=
  install orders Build.Q N c (coeffBits N+2) (Words.rowBits N) (keepBits N)
    (Regular.sampleBits N) (Words.boxBits N) id w p A T (Regular.samples N w)

theorem installSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N) (hr : r ≤ N.sqrt)
    (hR : Line.precise N (reader b R)) (w p : Bool) (c : ℕ) (A : PreparedZ)
    (he : (readInterval N s Build.Q orders A l r).data =
      (readInterval N s Build.Q orders (model N b R w p) l r).data) :
    let T := standardRows N (denominator N) (c+1)
    ‖Series.val (query (standard N c w p A T) s l r) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
      8*wideTol N s + (124+1/4)*stepSize c := by
  intro T
  let j := coeffBits N + 2
  let m := Regular.mass N w
  let a := c+1+extra (rotateCap orders id N T)
  let f := endpointCap orders Build.Q N m A w
  let g := c+extra (regularCap orders N m T)
  let I := Interp.prepare orders N a
  let P := Single.build N N.sqrt (Single.needed N (Single.bits N.sqrt c))
  let G := Regular.model N g w
  let x := (sampleInterval N s Build.Q orders p A T l r).data
  let y := Interp.runWith orders id N s a (Words.rowBits N) (c+1) p I x
  let z := Single.applyBoth N s N.sqrt c w p P y
  let t := Parts.runWith orders N s j l r (keepBits N) w p G z
  have ht : seeded N T := ⟨(Center.setup N (denominator N) (c+1)).1,rfl⟩
  have hh : orderedJobs N s r (readInterval N s Build.Q orders A l r).data.1 ∧
      orderedJobs N s (l-1) (readInterval N s Build.Q orders A l r).data.2 := by
    rw [he]
    exact intervalRange hn hs l r hr b w p R
  obtain ⟨hx,hy,hz⟩ := inputsBound (l:=l) (r:=r) ht hs A hh m w p a (Words.rowBits N) c I P
  have hb : Fields.budget orders Build.Q N s m w p t ≤ f+f :=
    finalBound hs id Build.Q m a (Words.rowBits N) c j (keepBits N) l r w p A T I P G
  have h₀ := (Level.preparedSpec hn hs hR l r hr w p (c+1)).2.2.2
  have h₁ := (Interp.errorWith N s j l r a (c+1) w p x).trans
    ((mul_le_mul_of_nonneg_left (errorUnit (c+1) hx) (by norm_num : (0:ℝ) ≤ 192)).trans_eq
      (show 192*(stepSize (c+1)/4) = 48*stepSize (c+1) by ring))
  have h₂ := Single.errorWith (N:=N) (k:=N.sqrt) (by omega) s j l r c w p y hy
  have h₃ := (Parts.errorWith N s j l r g w p z).trans
    ((mul_le_mul_of_nonneg_left (errorUnit c hz) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
      (show 8*(stepSize c/4) = 2*stepSize c by ring))
  have h₄ := (Fields.errorWith N s (c+extra (f+f)) w p t).trans (errorUnit c hb)
  have heq : x = (sampleInterval N s Build.Q orders p (model N b R w p) T l r).data := by
    simp only [x,sampleInterval,he]
  have first : ‖(servedValue N s j r (c+1) w p x.1 -
      servedValue N s j (l-1) (c+1) w p x.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
        8*wideTol N s + 192*stepSize (c+1) := by
    rw [heq]
    exact h₀
  exact Batch.accumulate first h₁ h₂ h₃ h₄

