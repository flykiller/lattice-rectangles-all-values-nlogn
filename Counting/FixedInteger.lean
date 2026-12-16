import RoundBasic
import FastFieldCore
import FixedResult
namespace Rectangles.Analysis.Line.Fixed
open Finset Safe Far
-- These definitions run directly on integers. Denominators are positive
-- on the paths certified below. Halfway cases round towards positive infinity.
def dotZ {m : ℕ} (a b : Fin m → VecZ) : VecZ :=
  ∑ j : Fin m, times (a j) (b j)

def projectZ (bitsIn bitsOut m width i power : ℕ) (weight : Bool) (x : ℤ) :=
  let u := x*(if weight then (i:ℤ) else 1)*(i:ℤ)^power*2^bitsOut
  let v := (2:ℤ)^bitsIn*m*(width:ℤ)^power
  nearest u v

def increment {m : ℕ} (bitsIn bitsOut width i power : ℕ) (p reserved : Bool)
    (a b : Fin m → VecZ) : VecZ :=
  if reserved then 0 else
    let x := dotZ a b
    let f := projectZ bitsIn bitsOut m width i power p
    (f x.1,f x.2)

noncomputable section
open scoped Classical
set_option maxRecDepth 8192
variable {N d n : ℕ}

theorem dotEq (A B : ℕ) {m : ℕ} (a b : Fin m → VecZ) :
    unpack (A+B) (dotZ a b) = ∑ j, unpack A (a j)*unpack B (b j) := by
  simp only [dotZ,unpackSum,timesEq]

theorem projectEq {m width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (A B i k : ℕ) (p : Bool) (x : ℤ) :
    projectZ A B m width i k p x =
      round ((if p then (i:ℝ) else 1)*((x:ℝ)/2^A/m)*((i:ℝ)/width)^k*2^B) := by
  unfold projectZ
  dsimp only
  rw [nearestEq _ _ (by positivity)]
  congr 1
  cases p <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;>
    rw [div_pow] <;> field_simp

theorem incrementEq {m width : ℕ} (hm : 0 < m) (hw : 0 < width)
    (A B C i k : ℕ) (p : Bool) (a b : Fin m → VecZ) :
    increment (A+B) C width i k p false a b =
      encode C ((if p then (i:ℂ) else 1)*
        ((∑ j, unpack A (a j)*unpack B (b j))/(m:ℂ))*(((i:ℝ)/width:ℝ):ℂ)^k) := by
  have h : (if p then (i:ℂ) else 1) = ((if p then (i:ℝ) else 1 : ℝ):ℂ) := by
    cases p <;> simp
  rw [← dotEq,h,← Complex.ofReal_pow]
  simp only [increment,Bool.false_eq_true,ite_false,projectEq hm hw,encode,
    Complex.mul_re,Complex.mul_im,Complex.div_natCast_re,Complex.div_natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add,unpack]

def sourceDigits (N : ℕ) (k : LeafKey) (w : Bool) (i : ℕ) (a : Fin Nodal.orders) :=
  encode (inputBits N) (leafTerm N k w i (Nodal.fixed a))
def phaseDigits (N d : ℕ) (a : Fin Nodal.orders) :=
  encode (phaseBits N) (phaseWeight d a)

def integerStep (N : ℕ) (k : LeafKey) (w p : Bool) (d j i : ℕ) :=
  increment (inputBits N + phaseBits N) (keepBits N) (leafM N) i (d-j) p
    (decide (poleDigit N k i)) (sourceDigits N k w i) (phaseDigits N d)

theorem integerStepEq (N : ℕ) (k : LeafKey) (w p : Bool) (d j i : ℕ) :
    integerStep N k w p d j i = encode (keepBits N) (cell N k w p d j i) := by
  by_cases h : poleDigit N k i
  · simp [integerStep,h,increment,cell,encode]
    rfl
  rw [integerStep,decide_eq_false h,incrementEq sizePos (show 0 < leafM N from (balanced N).pos),
    cell,ite_eq_right h]
  rfl

def integerColumn (N : ℕ) (k : LeafKey) (w p : Bool) (d j : ℕ) :=
  Build.fill (0:VecZ) (fun i a => integerStep N k w p d j (i+1) + a) (leafM N)

theorem integerColumnEq (N : ℕ) (k : LeafKey) (w p : Bool) (d j : ℕ) :
    integerColumn N k w p d j = write N k w p d j := by
  simp only [integerColumn,integerStepEq,write,accumulate]

def integerLeaf (N : ℕ) (w : Bool) (k : LeafKey) : Leaf :=
  ⟨(Build.fill Tips.empty (tipsStepAt N k) (leafM N)).out,
   Array.ofFn fun d : Fin Nodal.orders =>
     Array.ofFn fun j : Fin (d.val+1) =>
       ((integerColumn N k w false d j).out,(integerColumn N k w true d j).out)⟩

def integerAll (N : ℕ) (w : Bool) : Cache :=
  axisStore (8193*rad N^3) fun a =>
  axisStore 16385 fun b =>
  axisStore (16385*rad N^5) fun c =>
  integerLeaf N w ((a,b),(c,(leafDigit N (Line.leafB N 0)).2))

theorem integerAllEq (N : ℕ) (w : Bool) : integerAll N w = putAll N w := by
  simp only [integerAll,putAll,integerLeaf,putLeaf,integerColumnEq]

def integerBuild (N : ℕ) : TablesOut :=
  let cache := both (integerAll N)
  let index := Build.book N
  let R := fromCache N index cache
  ⟨both (fun w => both (nodeBanks R N w)),cache,index⟩

def integerCount (N n : ℕ) :=
  if 2^32 ≤ N then
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N))
      (batchInput (integerBuild N) N)) n
  else routedCount N n

theorem integerCountEq (N n : ℕ) : integerCount N n = count N n := by
  have he : integerAll N = putAll N := funext (integerAllEq N)
  simp only [integerCount,count,integerBuild,build,he]

theorem integerCountCorrect (h : n ≤ N) :
    integerCount N n = ((Geometry.rectangles n).card : ℤ) :=
  (integerCountEq N n).trans (countCorrect h)

theorem integerResult (hn : 2^32 ≤ N) (h : n ≤ N) :
    integerCount N n = ((Geometry.rectangles n).card : ℤ) ∧
    tableWork Build.Q Build.D N ≤ workConstant Build.Q Build.D*N*(precision N+1) ∧
    readerJobs (reader N) N ≤ 18944000*N ∧
    boxEntries Build.Q Build.D N ≤ (Build.numFields Build.Q Build.D+2)*Nodal.bankConstant globalCap*N ∧
    signedBits N ≤ 21*precision N + 3*(2*precision N/5) + 131 + matrixBits + Nat.clog 2 Nodal.orders ∧
    ∀ k w p d j i, d < Nodal.orders → i ≤ leafM N →
      fits (signedBits N) ((integerColumn N k w p d j).out.getD i 0) := by
  simp only [integerCountEq,integerColumnEq]
  exact result hn h

end
end Rectangles.Analysis.Line.Fixed
