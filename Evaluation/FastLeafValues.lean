import FastLeafRound
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

open Finset _root_.Rectangles.Analysis.Tree
def checked (m n N : ℕ) (w : Bool) (k : LeafKey) (i a : ℕ) :=
  let b := inputWidth m n N
  probe b (b+16) (kernel n N w k i a)

def compute (m n N : ℕ) (w : Bool) : Source :=
  fun k i a => (checked m n N w k i a).1

def material (N : ℕ) (w : Bool) : Cache :=
  let m := Catalogue.bitsQ Catalogue.columns
  build N (compute m (Nodal.stepsFor m+1) N w)

noncomputable section
open scoped Classical

def values (N : ℕ) (w : Bool) := compute matrixBits orders N w

theorem sourceError (k : LeafKey) (w : Bool) (hf : ¬poleDigit N k i) (a : Fin orders) :
    ‖unpack (inputBits N) (values N w k i a.val) - leafTerm N k w i (Nodal.fixed a)‖ ≤
      stepSize (inputBits N) := by
  rw [values,compute,checked,inputEq]
  exact probeBound (kernelGood N k w i hf a) _ (by omega)

theorem sourceEq (k : LeafKey) (w : Bool) (hf : ¬poleDigit N k i) (a : Fin orders)
    (ok : (checked matrixBits orders N w k i a.val).2 = true) :
    values N w k i a.val = sourceDigits N k w i a := by
  rw [values,compute,sourceDigits,← inputEq]
  exact probeExact (kernelGood N k w i hf a) ok

def product (N : ℕ) (a : VecZ) (v : ℂ) := unpack (inputBits N) a * quant (phaseBits N) v

theorem productError {z v : ℂ} {t : VecZ} (ha : ‖unpack (inputBits N) t-z‖ ≤ stepSize (inputBits N)) (hz : ‖z‖ ≤ ceiling N) (hv : ‖v‖ = 1) :
    ‖product N t v - z*v‖ ≤ 3*stepSize (inputBits N) := by
  let a := unpack (inputBits N) t
  let b := quant (phaseBits N) v
  have hb : ‖b‖ ≤ 2 := by
    rw [← sub_add_cancel b v]
    have he := (norm_add_le (b-v) v).trans
      (add_le_add ((quantBound _ _).trans (stepSmall _)) hv.le)
    exact he.trans_eq (by norm_num)
  rw [show product N t v - z*v = (a-z)*b+z*(b-v) by change a*b-_ = _; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul ha hb (norm_nonneg _) (by unfold stepSize; positivity))
    (mul_le_mul hz (quantBound _ _) (norm_nonneg _) (by unfold ceiling; positivity))).trans_eq
      (by rw [phaseBudget]; ring)

def harmonic (N : ℕ) (k : LeafKey) (w : Bool) (i d : ℕ) :=
  average fun a => product N (values N w k i a.val) (phaseWeight d a)

theorem harmonicError (hn : 2^32 ≤ N) (k : LeafKey) (hf : ¬ poleDigit N k i)
    (w : Bool) (hd : d < Nodal.orders) :
    ‖harmonic N k w i d - (Nodal.leafPoly N k w i).coeff d‖ ≤ 3*stepSize (inputBits N) := by
  rw [Nodal.leafPoly,← componentEq _ hd]
  exact avgError (fun a => productError (sourceError k w hf a) (pointCap hn k hf w a) (unitPhase _ _))

def cell (N : ℕ) (k : LeafKey) (w p : Bool) (d j i : ℕ) :=
  if poleDigit N k i then (0:ℂ) else
    mult N i p * harmonic N k w i d * (rel N i:ℂ)^(d-j)

theorem cellError (hn : 2^32 ≤ N) (hi : i ≤ leafM N) (k : LeafKey) (w p : Bool)
    (hd : d < Nodal.orders) (j : ℕ) :
    ‖cell N k w p d j i - Nodal.leafCell N k w p d j i‖ ≤ stepSize (keepBits N) := by
  rw [cell,Nodal.leafCell]
  split
  · rw [sub_self,norm_zero]; unfold stepSize; positivity
  · rename_i hf
    rw [mult,← mul_sub_right_distrib,← mul_sub,norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (attenuate hi _)).trans
      ((mul_le_mul (multCap hi p) (harmonicError hn k hf w hd) (norm_nonneg _)
        (by positivity)).trans (scaledBudget N))


theorem evaluatedStep (N : ℕ) (k : LeafKey) (w p : Bool) (d j i : ℕ) :
    step matrixBits orders N (values N w) (phases orders (phaseBits N)) k p d j i =
      encode (keepBits N) (cell N k w p d j i) := by
  by_cases hp : poleDigit N k i
  · rw [step,ite_eq_left ((Short.nearEq ..).mpr hp),cell,ite_eq_left hp]
    simp [encode]
    rfl
  rw [step,ite_eq_right (mt (Short.nearEq ..).mp hp),readPhaseEq,inputEq,phaseEq,keepEq,
    show Short.width N = leafM N from rfl,incrementEq Fixed.sizePos (show 0 < leafM N from (balanced N).pos),
    cell,ite_eq_right hp]
  rfl

def stored (N : ℕ) (w : Bool) (k : LeafKey) :=
  leaf matrixBits orders N (values N w) (phases orders (phaseBits N)) k

def write (N : ℕ) (k : LeafKey) (w p : Bool) (d j : ℕ) :=
  accumulate (keepBits N) (leafM N) (cell N k w p d j)

theorem evaluatedColumn (N : ℕ) (k : LeafKey) (w p : Bool) (d j : ℕ) :
    column matrixBits orders N (values N w) (phases orders (phaseBits N)) k p d j =
      (write N k w p d j).out := by
  simp only [column,evaluatedStep,write,accumulate]
  rfl

theorem pairEq (N : ℕ) (w : Bool) (k : LeafKey) {d j : ℕ}
    (hd : d < Nodal.orders) (hj : j < d+1) :
    fetchPair (stored N w k) d j =
      ((write N k w false d j).out,(write N k w true d j).out) := by
  simp only [fetchPair,stored,leaf,tabGet _ _ hd,tabGet _ _ hj,evaluatedColumn]

theorem fetchEq (hn : 2^32 ≤ N) (hl : l ≤ N.sqrt) (s : ℝ) (w : Bool) :
    Fixed.fetch N (material N w) (Nodal.leafKey N s l) = stored N w (Nodal.leafKey N s l) := by
  have h := Nodal.leafKeyFits hn hl s
  simp only [leafKeys,mem_product,mem_singleton] at h
  simp only [material,build,Catalogue.bitsEq,cache,Fixed.fetch,phaseEq,verticalEq,
    show Short.radius N = Line.rad N from rfl,axisExact _ _ h.1.1,axisExact _ _ h.1.2,
    axisExact _ _ h.2.1,← h.2.2]
  rfl



