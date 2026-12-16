import FastLeafUpper
import FastRegSpec
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far Level Transfer
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

theorem upperError {u : Code} {z : ℂ} (h : Good u z) (b : ℕ) (hg : 4 ≤ k) :
    ‖unpack b (upper b k u) - z‖ ≤ stepSize b := by
  let v := u.eval (b+k)
  change ‖unpack b (shrink (2^k) (v + ((1,1):VecZ))) - z‖ ≤ _
  rw [shrinkEq b k]
  apply rounded
  rw [unpackAdd,add_comm,add_sub_assoc]
  have hu : ‖unpack (b+k) (1,1)‖ ≤ 2*stepSize (b+k) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [unpack,Int.cast_one,abs_of_pos (by positivity : 0 < (1:ℝ)/2^(b+k)),stepSize]
    ring_nf
    exact le_rfl
  have hh : 4*3 ≤ 2^k := (show 4*3 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) hg)
  refine (norm_add_le _ _).trans ((add_le_add hu (h.accurate _)).trans ?_)
  have ht := precisionStep b k 3 hh
  push_cast at ht
  linarith only [ht]

def quick (m n N : ℕ) (w : Bool) := upperSource m n N 4 w
def quickCache (N : ℕ) (w : Bool) := upperCache N 4 w
noncomputable def quickValues (N : ℕ) (w : Bool) := atBits N 4 w

theorem quickError (k : LeafKey) (w : Bool) (hf : ¬poleDigit N k i) (a : Fin orders) :
    ‖unpack (inputBits N) (quickValues N w k i a.val) - leafTerm N k w i (Nodal.fixed a)‖ ≤
      stepSize (inputBits N) := by
  rw [quickValues,atBits,upperSource,inputEq]
  exact upperError (kernelGood N k w i hf a) _ le_rfl

open Lean
set_option maxHeartbeats 24000000 in
run_cmd do
  Elab.Command.liftCoreM do
    Rectangles.RegReplay.specialize ``RegData.querySpec
      [(``material,``quickCache),(``values,``quickValues),(``compute,``quick),
       (``sourceError,``quickError)] `Directed

def prepareQuick (N b : ℕ) (R : ReadZ) (w p : Bool) :=
  Online.prepare N b R w p (quickCache N w) (RegData.vector N w)

theorem quickSpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) :
    let S := prepareQuick N b R w p
    ∀ s l r : ℕ, s < grid N → r ≤ N.sqrt →
      ‖Series.val (Online.query S s l r) - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
        8*wideTol N s + stepSize (coeffBits N) :=
  Directed.Rectangles.Analysis.Digits.Fast.RegData.querySpec hn hR w p

