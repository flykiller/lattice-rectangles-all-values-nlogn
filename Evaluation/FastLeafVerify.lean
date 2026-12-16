import FastLeafBank
import FastLeafValues
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | t+1 => f t && allBelow f t

theorem below {f : ℕ → Bool} (h : allBelow f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

def axisOK (r : ℕ) (f : ℤ → Bool) :=
  allBelow (fun i => f ((i:ℤ)-r)) (2*r+1)

theorem axisCongr {α : Type} {g : ℤ → Bool} {f f' : ℤ → α} (ok : axisOK r g = true)
    (h : ∀ t, g t = true → f t = f' t) : axisStore r f = axisStore r f' := by
  unfold axisStore
  congr 1
  funext t
  exact h _ (below ok t.isLt)

def keyOK (m n N : ℕ) (w : Bool) (k : LeafKey) :=
  allBelow (fun t => Short.near N k (t+1) ||
    allBelow (fun a => (checked m n N w k (t+1) a).2) n) (Short.width N)

def verify (m n N : ℕ) (w : Bool) :=
  axisOK (8193*Short.radius N^3) fun a =>
  axisOK 16385 fun b =>
  axisOK (16385*Short.radius N^5) fun c =>
    keyOK m n N w ((a,b),(c,Short.vertical N (Short.width N)))

def certified (N : ℕ) (w : Bool) :=
  let m := Catalogue.bitsQ Catalogue.columns
  verify m (Nodal.stepsFor m+1) N w

theorem localStep {k : LeafKey} (ok : keyOK matrixBits orders N w k = true)
    (hi : i < Short.width N) (p : Bool) (d j : ℕ) :
    step matrixBits orders N (values N w) (phases orders (phaseBits N)) k p d j (i+1) =
      integerStep N k w p d j (i+1) := by
  classical
  by_cases hp : poleDigit N k (i+1)
  · rw [step,ite_eq_left ((Short.nearEq ..).mpr hp)]
    simp [integerStep,hp,increment]
  · have hm := mt (Short.nearEq N k (i+1)).mp hp
    have hh := below ok hi
    rw [Bool.or_eq_true] at hh
    have hs : (fun a : Fin orders => values N w k (i+1) a.val) = sourceDigits N k w (i+1) :=
      funext fun a => sourceEq k w hp a (below (hh.resolve_left hm) a.isLt)
    rw [step,ite_eq_right hm,hs,readPhaseEq,inputEq,phaseEq,keepEq,integerStep,decide_eq_false hp]
    rfl

theorem columnChecked {k : LeafKey} (ok : keyOK matrixBits orders N w k = true)
    (p : Bool) (d j : ℕ) :
    column matrixBits orders N (values N w) (phases orders (phaseBits N)) k p d j =
      (integerColumn N k w p d j).out := by
  unfold column integerColumn
  change _ = (Build.fill (0:VecZ) (fun i a => integerStep N k w p d j (i+1) + a) (Short.width N)).out
  generalize he : Short.width N = t
  have ht := le_of_eq he.symm
  clear he
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Build.fill,ih (by omega),localStep ok (show t < Short.width N by omega)]

theorem leafChecked {k : LeafKey} (ok : keyOK matrixBits orders N w k = true) :
    leaf matrixBits orders N (values N w) (phases orders (phaseBits N)) k = integerLeaf N w k := by
  rw [leaf,Short.tipsEq _ _ w]
  simp only [columnChecked ok,integerLeaf]

theorem materialEq (ok : certified N w = true) : material N w = integerAll N w := by
  simp only [certified,material,build,Catalogue.bitsEq] at ok ⊢
  unfold verify at ok
  unfold cache integerAll
  simp only [phaseEq,verticalEq] at ok ⊢
  refine axisCongr ok fun a ha => ?_
  refine axisCongr ha fun b hb => ?_
  refine axisCongr hb fun c hc => ?_
  exact leafChecked hc

