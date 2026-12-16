import FastFieldCore
import FastRegQuery
import FixedInteger
namespace Rectangles.Analysis.Digits.Fast.Short
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def den (N : ℕ) : ℤ := 16384*(radius N : ℤ)^3*width N
def numAt (N : ℕ) (k : LeafKey) (i : ℕ) : ℤ := k.1.1 * width N + k.2.1 * i
def liftAt (N : ℕ) (k : LeafKey) (i : ℕ) := nearest (numAt N k i) (den N)
def near (N : ℕ) (k : LeafKey) (i : ℕ) : Bool :=
  decide (|numAt N k i - liftAt N k i * den N| ≤ 32*(radius N : ℤ)*width N)

def update (N : ℕ) (k : LeafKey) (j : ℕ) (t : Tips) :=
  if near N k (j+1) then extendTips t (j+1) else t

def prefixes (N : ℕ) (k : LeafKey) :=
  (List.range (width N)).foldl (fun (t : Array Tips) j =>
    t.push (update N k j (t.getD j .empty))) #[.empty]

theorem denPos (N : ℕ) : 0 < den N := by unfold den radius width; positivity

theorem pointEq (N : ℕ) (k : LeafKey) (i : ℕ) :
    (basePoint N k i).re = (numAt N k i : ℝ) / den N := by
  have hr : (radius N:ℝ) = growthR N := radEq N
  have hw : width N = leafM N := rfl
  have hx : 0 < (leafM N:ℝ) := by exact_mod_cast (show 0 < leafM N from (balanced N).pos)
  have hy : 0 < growthR N := by unfold growthR; positivity
  simp only [basePoint,leafUnpack,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,rel,leafD,leafG,leafH,numAt,den]
  push_cast
  rw [hr,hw]
  field_simp
  ring

theorem liftEq (N : ℕ) (k : LeafKey) (i : ℕ) :
    liftAt N k i = centerLift N k i := by
  rw [liftAt,nearestEq _ _ (denPos N),centerLift,pointEq]

theorem nearEq (N : ℕ) (k : LeafKey) (i : ℕ) :
    near N k i = true ↔ poleDigit N k i := by
  have hr : (radius N:ℝ) = growthR N := radEq N
  have hD : 0 < (den N:ℝ) := by exact_mod_cast denPos N
  have hy : 0 < growthR N := by unfold growthR; positivity
  have eq : leafH N * den N = (32:ℝ)*radius N*width N := by
    unfold den leafH
    push_cast
    rw [hr]
    field_simp
    ring
  rw [near,decide_eq_true_eq,poleDigit,Line.residual,pointEq,← liftEq,div_sub' hD.ne',mul_comm (den N : ℝ) (liftAt N k i : ℝ),
    abs_div,abs_of_pos hD,div_le_iff₀ hD,eq]
  norm_cast

theorem tipsEq (N : ℕ) (k : LeafKey) (w : Bool) :
    prefixes N k = (integerLeaf N w k).tips := by
  have hu : update N k = tipsStepAt N k := by
    funext j t
    by_cases h : near N k (j+1) = true
    · simp only [update,h,tipsStepAt,ite_eq_left ((nearEq _ _ _).mp h),ite_true]
    · simp only [update,ite_eq_right h,tipsStepAt,ite_eq_right (mt (nearEq _ _ _).mpr h)]
  unfold prefixes
  rw [hu,show width N = leafM N from rfl,integerLeaf]
  change _ = (Build.fill _ _ _).out
  rw [(Build.fillSpec _ _ _).1]
  generalize leafM N = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,Line.scan]

end Rectangles.Analysis.Digits.Fast.Short
