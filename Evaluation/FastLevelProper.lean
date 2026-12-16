import FastLevelExecute
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

open Finset _root_.Rectangles.Analysis.Tree
variable {m l r e : ℕ} {x : ℤ}

theorem fromCapture {S : Finset ℕ} {t : Tips} (hc : captures S l t)
    (hp : ∀ i ∈ S, 0 < i) (x y : ℤ) : proper (job x y (translate l t)) := by
  cases t with
  | empty | one => trivial
  | many a b c =>
    change Extremes S (l+a) (l+b) (l+c) at hc
    exact ⟨hp _ hc.lo,Nat.sub_pos_of_lt hc.lt⟩

theorem zeroCapture {S : Finset ℕ} {t : Tips} (hc : captures S 0 t)
    (hp : ∀ i ∈ S, 0 < i) (x y : ℤ) : proper (job x y t) := by
  have he : translate 0 t = t := by cases t <;> simp [translate]
  simpa only [he] using fromCapture hc hp x y

theorem focusProper (hn : 2^32 ≤ N) (hm : 0 < m) (hb : baseScale N ≤ m)
    (ht : m ≤ ceilingScale N) (hl : l ≤ r) (hr : r ≤ N.sqrt)
    (hw : r-l ≤ 2*Line.rad N*m) (hd : 0 < d)
    (hc : Nodal.closeTo N s m ((x:ℝ)/d)) :
    proper (dispatch N s m (packNear Build.Q Build.D
      (fetch N (Box.model N) x d (prepare N (Box.model N) s m l r))).data) := by
  classical
  have hk := ht.trans (Line.capBound N)
  have hN : 2 ≤ N := by omega
  unfold prepare
  dsimp only
  by_cases hf : Strip.flat (Strip.chart N s m l r) = true
  · rw [ite_eq_left hf,fetch]
    have hp : ∀ i ∈ rest N s m l r, 0 < i := by
      intro i hi
      exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (memRest.mp hi).1).1
    exact zeroCapture (Strip.tipsSpec hm hk hw hf) hp _ _
  · have hh := mt (Strip.flatEq hm hk s l r).mpr hf
    have he := suitableBox (suitableFrom (readyFrom hn) hb) hr hw hh
    have ho := Nodal.orientFits (Nodal.tileFits hc hN hr hm hk he)
    have hq := Box.runEq hd hc hN hm ht (hl.trans hr) he
    have hu := directEq hd hc hN hm ht (hl.trans hr) he
    rw [ite_eq_right hf,fetchBox]
    dsimp only
    unfold Box.region at hu hq
    rw [hu,Box.orientEq N x hd,Strip.chartEq hm hk]
    rw [Box.orientEq N x hd,Strip.chartEq hm hk] at hq
    have hv := Box.excluded ho hq
    have hp : ∀ i ∈ Nodal.residualIndices N ((x:ℝ)/d)
        (Nodal.orientZ N ((x:ℝ)/d) (tileChart N s m l r)), 0 < i := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hh' := (ho.inside j (mem_filter.mp hj).1).1
      unfold idx
      omega
    simp only [packNear,dispatch,onGrid,(cornersEq _ _ _).1]
    exact zeroCapture hv hp _ _

end Rectangles.Analysis.Digits.Fast.Level
