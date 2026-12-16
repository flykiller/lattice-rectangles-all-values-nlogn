import LocalCost
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree Polynomial
open scoped Classical
variable {N s t m d l r : ℕ}

def cellNumber (N s d : ℕ) := ⌊(s:ℝ)/grid N*(uniformPlan N d).J⌋₊

theorem cellNumberMul (N s d k : ℕ) (hp : k ≠ 0) :
    cellNumber N s (d*k) / k = cellNumber N s d := by
  have he : (uniformPlan N (d*k)).J = (uniformPlan N d).J * (k:ℝ) := by
    simp only [uniformPlan,Nat.cast_mul,mul_assoc]
  rw [cellNumber,cellNumber,he,← mul_assoc,Nat.mul_cast_floor_div_cancel hp]

theorem addressCoarse (hm : 0 < m) (hd : d ∣ m) (he : cellNumber N s m = cellNumber N t m) :
    cellNumber N s d = cellNumber N t d := by
  obtain ⟨k,hk⟩ := hd
  have hp : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; omega
  have h (u : ℕ) : cellNumber N u d = cellNumber N u m / k := by
    rw [hk,cellNumberMul N u d k hp]
  rw [h s,h t,he]

theorem sameMiddle (hn : 2 ≤ N) (hm : 0 < m) (he : cellNumber N s m = cellNumber N t m) :
    middle N s m = middle N t m := by
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hj : 0 < (uniformPlan N m).J := by unfold uniformPlan; dsimp; positivity
  have hh : address N s (uniformPlan N m).J = address N t (uniformPlan N m).J := by
    unfold address
    rw [← Int.natCast_floor_eq_floor (by positivity),← Int.natCast_floor_eq_floor (by positivity)]
    exact congrArg Nat.cast he
  have ht : middle N s m*↑(1:ℕ) = middle N t m*↑(1:ℕ) := by
    rw [middleEq,middleEq,sharedCenter _ _ _ _ hj,sharedCenter _ _ _ _ hj]
    unfold address at hh
    rw [hh]
  simpa using ht

theorem sameKept (he : middle N s m = middle N t m) (S : Finset ℕ) :
    kept N s m S = kept N t m S := by
  simp only [kept,farSet,offsetB,← middleEq,he]

abbrev Stack := List (ℕ × ℂ[X])
def stack (N s : ℕ) (w p : Bool) : List ℕ → Finset ℕ → Stack
  | [], _ => []
  | d::ds,S =>
    let U := kept N s d S
    (d,polyPart N s (uniformPlan N d).J w (wt N p) U) :: stack N s w p ds (S \ U)

def stackEval (N s : ℕ) : Stack → ℂ
  | [] => 0
  | (d,P)::xs => P.eval (localX N s (uniformPlan N d).J : ℂ) + stackEval N s xs

theorem stackSpec (N s : ℕ) (w p : Bool) (ds : List ℕ) (S : Finset ℕ) :
    stackEval N s (stack N s w p ds S) = onlyFar N s w p ds S := by
  induction ds generalizing S with
  | nil => rfl
  | cons d ds ih => simp only [stack,stackEval,onlyFar,valuePart,ih]

theorem stackShare (hn : 2 ≤ N) (hm : 0 < m) (he : cellNumber N s m = cellNumber N t m)
    (w p : Bool) (ds : List ℕ) (S : Finset ℕ) (hd : ∀ i ∈ ds, i ∣ m) :
    stack N s w p ds S = stack N t w p ds S := by
  induction ds generalizing S with
  | nil => rfl
  | cons d ds ih =>
    have hv := hd d (by simp)
    have h := sameMiddle hn (Nat.pos_of_dvd_of_pos hv hm) (addressCoarse hm hv he)
    have hc : cell N s (uniformPlan N d).J w = cell N t (uniformPlan N d).J w := by
      funext i; simp only [Far.cell,offsetB,← middleEq,h]
    simp only [stack,polyPart,sameKept h,hc]
    rw [ih _ (fun i hi => hd i (by simp [hi]))]

def outside (N s m l r : ℕ) :=
  Ioc l r \ (if flatTile N s m l r then rest N s m l r else chartSet (tileChart N s m l r))

def farData (N s m l r : ℕ) (w p : Bool) (ds : List ℕ) :=
  stack N s w p (ds ++ [m]) (outside N s m l r)

theorem dataShare (hn : 2 ≤ N) (hm : 0 < m) (he : cellNumber N s m = cellNumber N t m)
    (l r : ℕ) (w p : Bool) (ds : List ℕ) (hd : ∀ i ∈ ds, i ∣ m) :
    farData N s m l r w p ds = farData N t m l r w p ds := by
  have hx := sameMiddle hn hm he
  have hc : tileChart N s m l r = tileChart N t m l r := by simp only [tileChart,hx]
  have ho : outside N s m l r = outside N t m l r := by
    rw [outside,outside,flatTile,flatTile,hc,rest,rest,sameKept hx]
  rw [farData,farData,ho]
  apply stackShare hn hm he
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact hd _ h
  · rw [List.mem_singleton.mp h]

end Rectangles.Analysis.Line
