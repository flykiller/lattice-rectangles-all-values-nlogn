import FastChartSlots
import FastTransferDelta
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N s m b : ℕ}


def roll (A : ℕ → Weights) (b k N d D m : ℕ) (w p : Bool) (R : ReadZ)
    (C : ChildZ) (j : ℕ) (prev : Array Pile) :=
  let a := j*d
  let r := (j+1)*d
  let l := a/D*D
  Array.ofFn fun i : Fin (16*N.sqrt*m) =>
    let t := rep N m i.val
    let v := inheritZ N t r C ++ [(m,fit A b k (delta N R d t m l a r w p C))]
    if l = a then v else merge (prev.getD i.val []) v

theorem getEq (k : ℕ) (v : Array Pile) (i : ℕ) :
    (v.map (decode k)).getD i [] = decode k (v.getD i []) := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases v[i]? <;> rfl

theorem decodeAppend (k : ℕ) (v : Pile) (m : ℕ) (a : Coeffs) :
    decode k (v ++ [(m,a)]) = decode k v ++ [(m,poly k a)] := by
  simp [decode]

theorem rollEq (b N d D m : ℕ) (w p : Bool) (R : ReadZ)
    (C : ChildZ) (j : ℕ) (prev : Array Pile) :
    let k := coeffBits N+2
    (roll line b k N d D m w p R C j prev).map (decode k) =
      nodeRoll N d D m w p (reader b R) (view k C) j (prev.map (decode k)) := by
  intro k
  have mapOfFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → β) :
      (Array.ofFn f).map g = Array.ofFn (fun i => g (f i)) := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp
  have he : rep N m = representative N m := rfl
  simp only [roll,nodeRoll,mapOfFn,he,Line.bins,k,getEq,apply_ite (decode _),
    mergeEq,decodeAppend,inheritEq,fitEq,deltaEq _ (coeffBits N+2)]

def rolled (A : ℕ → Weights) (b k N d D m : ℕ) (w p : Bool)
    (R : ReadZ) (C : ChildZ) : ℕ → Array Pile
  | 0 => #[]
  | j+1 => roll A b k N d D m w p R C j (rolled A b k N d D m w p R C j)

theorem rolledEq (b N d D m : ℕ) (w p : Bool) (R : ReadZ) (C : ChildZ) (j : ℕ) :
    let k := coeffBits N+2
    (rolled line b k N d D m w p R C j).map (decode k) =
      nodeRolled N d D m w p (reader b R) (view k C) j := by
  intro k
  induction j with
  | zero => simp [rolled,nodeRolled]
  | succ j ih =>
    rw [rolled,nodeRolled]
    exact (rollEq b N d D m w p R C j _).trans (congrArg _ ih)

end Rectangles.Analysis.Digits.Fast.Transfer
