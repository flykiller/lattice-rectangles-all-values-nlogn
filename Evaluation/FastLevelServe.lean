import FastRowCode
import FastLevelCore
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

theorem serveCost (N s d e : ℕ) (p : Bool) (T : RowTables) (z : Option Bundle) :
    (serve N s d e p T z).reads ≤ 4*rowCap d := by
  cases z with
  | none => exact Nat.zero_le _
  | some v =>
    have h := executeCost N s d p T
    rw [serve]
    dsimp only
    rw [show 4*rowCap d = rowCap d+rowCap d+rowCap d+rowCap d by ring]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (h _)

noncomputable def servedValue (N s k e b : ℕ) (w p : Bool) : Option (Bundle × RowsOut) → ℂ
  | none => 0
  | some (z,a) =>
    let f := evaluated N s b w p
    (core N s k w p z.high + f a.high) +
    (core N s k w p z.mid + f a.mid) +
    (core N s k w p z.low + f a.low) +
    (leafCore N s e p z.tail + f a.tail)

theorem sumPair {a b c d : ℂ} {u v : ℝ} (h : ‖a-b‖ ≤ u) (g : ‖c-d‖ ≤ v) :
    ‖(a+c)-(b+d)‖ ≤ u+v := by
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h g)

theorem shifted {a b : ℂ} {u : ℝ} (c : ℂ) (h : ‖a-b‖ ≤ u) :
    ‖(c+a)-(c+b)‖ ≤ u := by rwa [add_sub_add_left_eq_sub]

theorem serveError (hn : 2^32 ≤ N) (s k e b : ℕ) (w p : Bool) (z : Option Bundle)
    (hz : orderly N s e z) :
    let out := serve N s Nodal.orders e p (standardRows N (denominator N) b) z
    ‖servedValue N s k e b w p out.data - bundleValue N s k e w p z‖ ≤ 4*rowTol b := by
  cases z with
  | none =>
    have hh := tolPos b
    simpa only [serve,servedValue,bundleValue,sub_self,norm_zero] using
      (show 0 ≤ 4*rowTol b by positivity)
  | some v =>
    let L := balanced N
    have h1 := Nat.le_of_dvd L.midPos L.divides
    have h2 := Nat.le_of_dvd L.topPos L.divides'
    have h := executeError (N:=N) (by omega) s b w p
    have hu := shifted (core N s k w p v.high) (h _ hz.1)
    have hm := shifted (core N s k w p v.mid) (h _ hz.2.1)
    have hl := shifted (core N s k w p v.low) (h _ hz.2.2.1)
    have ht := shifted (leafCore N s e p v.tail) (h _ hz.2.2.2)
    have he := sumPair (sumPair (sumPair hu hm) hl) ht
    have c4 : width N 4 = L.top := rfl
    have c3 : width N 3 = L.mid := rfl
    have c2 : width N 2 = L.leaf := rfl
    rw [c4,c3,c2,coreEq hn L.topPos le_rfl,coreEq hn L.midPos h2,
      coreEq hn L.pos (h1.trans h2),leafCoreEq] at he
    simp only [serve,servedValue,bundleValue,c4,c3,c2]
    exact he.trans (le_of_eq (by ring))

end Rectangles.Analysis.Digits.Fast.Level
