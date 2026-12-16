import FastFieldAudit
namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open Interp (Ball)
open Regular (natZ)
open TransferWidth (Fr Scalar)
open Fields (Frame)
variable {L n q b N s i k : ℕ} {u t : Ball} {v : Array AxisData}
  {l : Fin 3} {T : Fields.Bank} {f : Frame} {C : ChartZ} {p : Bool}

theorem exactScaled {z : VecZ} (hb : b ≤ L) (hz : Bounded L z) :
    Fits (L+1) (Interp.exactZ b z) :=
  ⟨ratioBound (hz.up (Nat.le_succ L)) (by decide : 0 < 1)
    (Nat.one_le_two_pow (n:=0)) (by omega), hz.mag⟩

theorem altBound (n i : ℕ) : |Fields.alt n i| ≤ 1 := by
  unfold Fields.alt
  split <;> simp [abs_pow]

theorem invBound (hn : 3*n ≤ L) (e : Fin 2) (i : ℕ) :
    Fits (L+1) (Fields.signed (Fields.inverseCoeff n e i)) := by
  apply exactInput
  constructor
  · change |Fields.inverseCoeff n e i| ≤ (2:ℤ)^L
    have hh : 6*n ≤ 2^L := by
      by_cases hl : L = 0
      · rw [hl,pow_zero]; omega
      have ht := Nat.lt_two_pow_self (n:=L-1)
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ L),pow_succ]
      omega
    unfold Fields.inverseCoeff
    rw [abs_mul]
    by_cases hi : i < 6*n
    · have h : |if e.val = 0 then (1:ℤ) else (i:ℤ)+1| ≤ (2:ℤ)^L := by
        split
        · rw [abs_one]; exact one_le_pow₀ (by decide)
        · rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (show i+1 ≤ 2^L by omega)
      exact (mul_le_of_le_one_left (abs_nonneg _) (altBound ..)).trans h
    · simp [Fields.alt,hi]
  · exact (fitsNat (Nat.zero_le (2^L))).frac.im

def triCost (k : ℕ) := (k+1)*(k+4)
def poleCost (q : ℕ) := 2+q*(triCost q+2)+1
def planeCost (n : ℕ) := (n+1)*(triCost n+2)
def regularCost (n : ℕ) := n*(n+planeCost n+3)
def axisCost (n q : ℕ) := poleCost q + regularCost n + 2
def boxCost (n q : ℕ) := 3 * axisCost n q + 2

def triangleAudit (hb : b ≤ L) (hk : k ≤ L) (hi : i ≤ k)
    (hx : Fits (L+1) u) (hy : Fits (L+1) t)
    {read : ℕ → VecZ} (hr : ∀ j ≤ i, Bounded L (read j)) :
    Audit (L+1) (triCost k) (Fields.triangleZ b u t i read) := by
  unfold Fields.triangleZ
  refine Audit.up (Audit.sum (k:=k+3) (i+1) ?_) (Nat.mul_le_mul_right _ (by omega : i+1 ≤ k+1))
  intro j hj
  have hc := (fitsNat (Nat.choose_le_two_pow i j)).up (show i ≤ L+1 by omega)
  exact ((((Audit.pow hx j).mul (Audit.pow hy (i-j))).mul (Audit.input hc)).mul
    (Audit.input (exactScaled hb (hr j (by omega))))).up (by omega)

/-- Only the coordinates actually read by the two triangular loops are required. -/
structure FieldData (L n q b : ℕ) (v : Array AxisData) (f : Frame) (T : Fields.Bank) : Prop where
  size : 3*n ≤ L
  sizeQ : q ≤ L
  bits : b ≤ L
  x : Fits (L+1) f.x
  y : Fits (L+1) f.y
  z : Fits (L+1) f.z
  inv : Fits (L+1) f.inv
  coeff : ∀ i < n, Fits (L+1) (T.poly.data.getD i (natZ 0))
  pole : ∀ l : Fin 3, ∀ e : Fin 2, ∀ i < q, ∀ j ≤ i, Bounded L (poleAt v l.val e.val i j)
  plane : ∀ l : Fin 3, ∀ i < n, ∀ j ≤ i, ∀ r ≤ j, Bounded L (regularAt v l.val i j r)

namespace FieldData

def poles (h : FieldData L n q b v f T) (l : Fin 3) (e : Fin 2) :
    Audit (L+1) (poleCost q) (Fields.poles n q b v l f e) := by
  unfold Fields.poles
  refine ((Audit.pow h.inv (e.val+1)).up (show e.val+1 ≤ 2 by omega)).mul
     (Audit.sum (k:=triCost q+1) q ?_)
  intro i hi
  exact ((Audit.input (invBound h.size e i)).mul
    (triangleAudit h.bits h.sizeQ hi.le h.x h.y (h.pole l e i hi))).up (by omega)

def planeSum (h : FieldData L n q b v f T) (l : Fin 3) (hi : i < n) :
    Audit (L+1) (planeCost n) (Fields.plane b v l f.x f.y i) := by
  have hn := h.size
  unfold Fields.plane
  refine Audit.up (Audit.sum (k:=triCost n+1) (i+1) ?_) (Nat.mul_le_mul_right _ (by omega : i+1 ≤ n+1))
  intro j hj
  have hc := (fitsNat (Nat.choose_le_two_pow i j)).up (show i ≤ L+1 by omega)
  exact ((Audit.input hc).mul (triangleAudit h.bits (by omega : n ≤ L) (by omega : j ≤ n)
    h.x h.y (h.plane l i hi j (by omega)))).up (by omega)

def regular (h : FieldData L n q b v f T) (l : Fin 3) :
    Audit (L+1) (regularCost n) (Fields.regular n b v l f T) := by
  unfold Fields.regular
  refine Audit.sum (k:=n+planeCost n+2) n ?_
  intro i hi
  exact ((Audit.input (h.coeff i hi)).mul
    ((Audit.pow h.z i).mul (h.planeSum l hi))).up (by omega)

def axis (h : FieldData L n q b v f T) (l : Fin 3) (w : Bool)
    (hw : Fits (L+1) (Fields.weights N C p l)) :
    Audit (L+1) (axisCost n q) (Fields.axis n q N b w p C v l f T) := by
  cases w
  · exact ((Audit.input hw).mul ((h.poles l 0).neg.plus (h.regular l))).up (by unfold axisCost; omega)
  · exact ((Audit.input hw).mul ((h.poles l 1).plus (h.regular l))).up (by unfold axisCost; omega)

end FieldData

def boxAudit (h : FieldData L n q b v (Fields.frame N s T C) T)
    (hw : ∀ l, Fits (L+1) (Fields.weights N C p l)) (w : Bool) :
    Audit (L+1) (boxCost n q) (Fields.box n q N s b w p C v T) :=
  (((h.axis 0 w (hw 0)).plus (h.axis 1 w (hw 1))).plus (h.axis 2 w (hw 2))).up
    (by unfold boxCost; omega)

#print axioms boxAudit
end Rectangles.Analysis.Digits.Fast.RegularCount
