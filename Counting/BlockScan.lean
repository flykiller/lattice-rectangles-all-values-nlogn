import BlockStep
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D : ℕ}

def alignedLeft (d : ℕ) (f : ℕ → ℕ) :=
  ∀ i, f ((i+1)*d) = (i+1)*d ∨ (f ((i+1)*d) = f (i*d) ∧ f (i*d) ≤ i*d)

theorem parentLeft (hd : 0 < d) (hD : 0 < D) (hv : d ∣ D) :
    alignedLeft d (fun b => b/D*D) := by
  intro i
  dsimp only
  by_cases h : (i+1)*d/D = i*d/D
  · exact Or.inr ⟨by rw [h],Nat.div_mul_le_self ..⟩
  left
  have hh : i*d/D < (i+1)*d/D := lt_of_le_of_ne (Nat.div_le_div_right (by rw [Nat.succ_mul]; omega)) (Ne.symm h)
  have hu : i*d < (i+1)*d/D*D := (Nat.div_lt_iff_lt_mul hD).mp hh
  have hb := Nat.div_mul_le_self ((i+1)*d) D
  obtain ⟨t,ht⟩ := dvd_trans hv (dvd_mul_left D ((i+1)*d/D))
  rw [ht,mul_comm d t] at hu hb ⊢
  have hx := (Nat.mul_lt_mul_right hd).mp hu
  have hy := Nat.le_of_mul_le_mul_right hb hd
  rw [show t = i+1 by omega]

def rowAt (N d : ℕ) (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ) (i : ℕ) :=
  let m := localScale N d
  Array.ofFn fun j : Fin (bins N m) =>
    farData N (representative N m j.val) m (left (i*d)) (i*d) w p ds

def stepRow (N d : ℕ) (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ)
    (i : ℕ) (prev : Array Stack) :=
  let m := localScale N d
  let a := i*d
  let r := (i+1)*d
  let l := left r
  Array.ofFn fun j : Fin (bins N m) =>
    let s := representative N m j.val
    if l = r then stack N s w p (ds ++ [m]) ∅ else
      mergeStack (prev.getD j.val []) (stack N s w p (ds ++ [m]) (newFar N s m l a r))

theorem stepRowEq {left : ℕ → ℕ} (h : alignedLeft d left) (N : ℕ) (w p : Bool)
    (ds : List ℕ) (i : ℕ) :
    rowAt N d left w p ds (i+1) = stepRow N d left w p ds i (rowAt N d left w p ds i) := by
  unfold rowAt stepRow
  dsimp only
  apply congrArg Array.ofFn
  funext j
  rw [tabGet _ _ j.isLt]
  split
  · rename_i he
    rw [farData,he]
    simp [outside]
  · rename_i he
    obtain ⟨hh,hu⟩ := (h i).resolve_left he
    rw [hh]
    exact (farStep _ _ _ hu (by rw [Nat.succ_mul]; omega) _ _ _).symm

def scanRows (N d : ℕ) (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ) :=
  let init := rowAt N d left w p ds 0
  let T := scan init (stepRow N d left w p ds) (N.sqrt/d)
  Array.ofFn fun i : Fin (N.sqrt/d) => T.getD (i.val+1) init

theorem scanRowsEq {left : ℕ → ℕ} (h : alignedLeft d left) (N : ℕ) (w p : Bool) (ds : List ℕ) :
    scanRows N d left w p ds = buildRows N d left w p ds := by
  unfold scanRows buildRows
  dsimp only
  apply congrArg Array.ofFn
  funext i
  exact scanEq _ _ (rowAt N d left w p ds) rfl (stepRowEq h N w p ds) i.isLt

end Rectangles.Analysis.Line
