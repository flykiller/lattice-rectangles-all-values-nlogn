import SafeGrid
noncomputable section
namespace Rectangles.Analysis.Safe
open _root_.Rectangles.Analysis.Tree Finset
open scoped Classical

def sums (L : Layout) (f : ℕ → ℂ) (l r : ℕ) :=
  interval L (prepare L f f f f) l r

def left (L : Layout) (K j : ℕ) (f : ℕ → ℂ) :=
  if j ≤ K then sums L f 1 (j-1) else 0
def right (L : Layout) (K j : ℕ) (f : ℕ → ℂ) :=
  sums L f (max 1 (j-K)) ((j-1)/2)

theorem leftEq (L : Layout) (K j : ℕ) (f : ℕ → ℂ) :
    left L K j f = ∑ b ∈ leftSet K j, f b := by
  by_cases h : j ≤ K
  · simp only [left,leftSet,h,ite_true,sums,exactInterval L f Nat.one_pos]
  · simp [left,leftSet,h]

theorem rightEq (L : Layout) (K j : ℕ) (f : ℕ → ℂ) :
    right L K j f = ∑ b ∈ rightSet K j, f b :=
  exactInterval L f (by omega : 0 < max 1 (j-K)) _

def treeQuery (L : Layout) (N : ℕ) (w : Bool) (z : ℂ) (j : ℕ) :=
  let K := Nat.sqrt N
  let A := fun b : ℕ => geom (z^b)
  let B := fun b : ℕ => moment (z^b)
  let weighted := fun f : ℕ → ℂ => fun b : ℕ => (b:ℂ)/K*f b
  let X := left L K j
  let Y := right L K j
  if w then dDot N z j * ((j:ℂ)*X A - K*X (weighted A)) +
    dVal N z j * ((j:ℂ)*Y B - 2*K*Y (weighted B) - j*X B + K*X (weighted B))
  else dVal N z j * (X A - (rightSet K j).card - Y A)

theorem treeQueryEq (L : Layout) (N : ℕ) (w : Bool) (z : ℂ) (j : ℕ) :
    treeQuery L N w z j = query N w z j := by
  simp only [treeQuery,leftEq,rightEq,query,sum0,sum1]

def tableData (L : Layout) (N s : ℕ) :=
  let V := fun w => ∑ j ∈ indices (Nat.sqrt N), treeQuery L N w (safePoint N s) j
  pack (V false) (V true)

theorem dataEq (L : Layout) (N : ℕ) : tableData L N = safeData N := by
  funext s
  simp only [tableData,treeQueryEq,safeData,safeValues]

def balanced (N : ℕ) : Layout :=
  let q := Nat.clog 2 (Nat.sqrt N)
  let m := fun i : ℕ => 2^(i*q/5)
  ⟨m 2,m 3,m 4,by unfold m; positivity,
    pow_dvd_pow 2 (by omega : 2*q/5 ≤ 3*q/5),pow_dvd_pow 2 (by omega : 3*q/5 ≤ 4*q/5),
    by unfold m; positivity,by unfold m; positivity⟩

end Rectangles.Analysis.Safe
