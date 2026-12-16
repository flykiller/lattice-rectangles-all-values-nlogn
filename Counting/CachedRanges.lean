import CachedPrefix

namespace Rectangles.Analysis.Digits.Cached
open Line Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Tables where
  g0 : Array Cell
  g1 : Array Cell
  m0 : Array Cell
  m1 : Array Cell

def select (t : Tables) (w p : Bool) :=
  if w then (if p then t.m1 else t.m0) else (if p then t.g1 else t.g0)
def kernel (N : ℕ) (a : Code) (w p : Bool) (b : ℕ) :=
  let v := node N a b
  let c := if w then v.m else v.g
  if p then mul (num b) c else c
def table (N : ℕ) (a : Code) (w p : Bool) :=
  partialTable N.sqrt (scale N) (kernel N a w p) N.sqrt
def build (N : ℕ) (a : Code) : Tables :=
  ⟨table N a false false,table N a false true,table N a true false,table N a true true⟩
def upto (N : ℕ) (a : Code) (t : Tables) (w p : Bool) :=
  read N.sqrt (scale N) (kernel N a w p) (select t w p)
def left (N : ℕ) (a : Code) (t : Tables) (j : ℕ) (w p : Bool) :=
  upto N a t w p (if j ≤ N.sqrt then j-1 else 0)
def right (N : ℕ) (a : Code) (t : Tables) (j : ℕ) (w p : Bool) :=
  sub (upto N a t w p ((j-1)/2)) (upto N a t w p (max 1 (j-N.sqrt)-1))
def rightSize (K j : ℕ) := (j-1)/2+1-max 1 (j-K)

noncomputable section
variable {N s j : ℕ} {a : Code}

def value (z : ℂ) (w p : Bool) (b : ℕ) :=
  let x := if w then moment (z^b) else geom (z^b)
  if p then (b:ℂ)*x else x

theorem kernelGood (hn : 2 ≤ N) (ha : Good a (safePoint N s)) (w p : Bool)
    (b : ℕ) (hb : 0 < b) : Good (kernel N a w p b) (value (safePoint N s) w p b) := by
  have h := nodeGood hn ha hb
  cases w <;> cases p
  · exact h.g
  · exact (goodNum b).product h.g
  · exact h.m
  · exact (goodNum b).product h.m

theorem uptoGood (hn : 2 ≤ N) (ha : Good a (safePoint N s)) (w p : Bool) (hj : j ≤ N.sqrt) :
    Good (upto N a (build N a) w p j) (part (value (safePoint N s) w p) j) := by
  have he : select (build N a) w p = table N a w p := by cases w <;> cases p <;> rfl
  rw [upto,he]
  exact readGood _ (kernelGood hn ha w p) hj

theorem leftGood (hn : 2 ≤ N) (ha : Good a (safePoint N s)) (w p : Bool) (j : ℕ) :
    Good (left N a (build N a) j w p)
      (∑ b ∈ leftSet N.sqrt j, value (safePoint N s) w p b) := by
  have hv := uptoGood hn ha w p (show (if j ≤ N.sqrt then j-1 else 0) ≤ N.sqrt by split <;> omega)
  rw [partRange] at hv
  unfold left leftSet
  by_cases hj : j ≤ N.sqrt
  · simpa only [ite_eq_left hj] using hv
  · simpa [hj] using hv

theorem rightGood (hn : 2 ≤ N) (ha : Good a (safePoint N s)) (w p : Bool) (hj : j < 2*N.sqrt) :
    Good (right N a (build N a) j w p)
      (∑ b ∈ rightSet N.sqrt j, value (safePoint N s) w p b) := by
  let lo := max 1 (j-N.sqrt)
  have he : lo-1 ≤ (j-1)/2 := by unfold lo; omega
  have ht := (uptoGood hn ha w p (show (j-1)/2 ≤ N.sqrt by omega)).minus
    (uptoGood hn ha w p (show lo-1 ≤ N.sqrt by omega))
  rw [interval _ _ _ he, Nat.sub_add_cancel (show 1 ≤ lo by unfold lo; omega)] at ht
  exact ht

theorem rightSizeEq (K j : ℕ) : rightSize K j = (rightSet K j).card := by
  rw [rightSize,rightSet,Nat.card_Icc]

theorem tableSize (N : ℕ) (a : Code) (w p : Bool) :
    (select (build N a) w p).size = N.sqrt+1 := by
  have he : select (build N a) w p = table N a w p := by cases w <;> cases p <;> rfl
  rw [he]
  exact (partialTableSpec _ _ _ _).1

end
end Rectangles.Analysis.Digits.Cached
