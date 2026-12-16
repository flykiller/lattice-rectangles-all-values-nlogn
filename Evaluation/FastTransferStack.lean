import FastFarCore
import FastTransferRound
import FastTransferNodes
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N s m b : ℕ}

abbrev Tables := Array (Array Pile)
abbrev ChildZ := Option (ℕ × Tables)
abbrev ReadZ := ℕ → ℕ → Bool → Bool → Job → NodesZ

def fit (A : ℕ → Weights) (b k : ℕ) (v : NodesZ) : Coeffs :=
  Array.ofFn fun i : I => compute A b k v i.val

def plus (x y : Coeffs) : Coeffs :=
  Array.ofFn fun i : I => x.getD i.val 0 + y.getD i.val 0

def merge : Pile → Pile → Pile
  | [],_ => []
  | _,[] => []
  | (m,x)::xs,(_,y)::ys => (m,plus x y)::merge xs ys

noncomputable def poly (k : ℕ) (x : Coeffs) :=
  ∑ j ∈ range 94, Polynomial.C (unpack k (x.getD j 0)) * Polynomial.X^j

noncomputable def decode (k : ℕ) (x : Pile) : Stack :=
  x.map fun p => (p.1,poly k p.2)

theorem fitEq (N b : ℕ) (v : NodesZ) :
    poly (coeffBits N+2) (fit line b (coeffBits N+2) v) = storeV N (values b v) := by
  unfold poly storeV fit
  apply sum_congr rfl
  intro j hj
  rw [tabGet _ _ (mem_range.mp hj)]
  simp only [computeEq]

theorem fitError {v : NodesZ} {y : Values} (h : ∀ i, ‖unpack b (v i)-y i‖ ≤ deltaV N)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(poly (coeffBits N+2) (fit line b (coeffBits N+2) v)).eval z -
      (transformV y).eval z‖ ≤ 94*stepSize (coeffBits N) := by
  rw [fitEq]
  exact storeVError h hz

theorem plusEq (k : ℕ) (x y : Coeffs) : poly k (plus x y) = poly k x + poly k y := by
  unfold poly plus
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [tabGet _ _ (mem_range.mp hj)]
  simp only [unpackAdd,map_add,add_mul]

theorem mergeEq (k : ℕ) (x y : Pile) :
    decode k (merge x y) = mergeStack (decode k x) (decode k y) := by
  induction x generalizing y with
  | nil => simp [decode,mergeStack,merge]
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [merge,decode,List.map_cons,mergeStack,plusEq]
      exact congrArg (List.cons _) (ih ys)

end Rectangles.Analysis.Digits.Fast.Transfer
