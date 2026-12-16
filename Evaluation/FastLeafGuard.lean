import FastLeafProject
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open Line.ZTransform
open Nodal (orders)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c g : ℕ} {w p : Bool}

def fitsRow (m n N g : ℕ) (w : Bool) (k : LeafKey) (i : ℕ) (t : Array VecZ) :=
  let b := inputWidth m n N
  let v := Array.ofFn fun a : Fin n => region b g (kernel n N w k i a.val)
  let r := fun a : Fin n => v.getD a.val (⟨0,0⟩,⟨0,0⟩)
  allBelow (fun d => allBelow (fun j =>
    let f := fun p => projects (b + phaseWidth m n N) (keepWidth m n N)
      (Short.width N) i (d-j) p r (readPhase n t d)
    f false && f true) (d+1)) n

def fitsLeaf (m n N g : ℕ) (w : Bool) (k : LeafKey) (t : Array VecZ) :=
  allBelow (fun i => Short.near N k (i+1) || fitsRow m n N g w k (i+1) t) (Short.width N)

def fitsCache (N g : ℕ) (w : Bool) :=
  let m := Catalogue.bitsQ Catalogue.columns
  let n := Nodal.stepsFor m+1
  let t := phases n (phaseWidth m n N)
  axisOK (8193*Short.radius N^3) fun a =>
  axisOK 16385 fun b =>
  axisOK (16385*Short.radius N^5) fun c =>
    fitsLeaf m n N g w ((a,b),(c,Short.vertical N (Short.width N))) t

theorem upperInside (b g : ℕ) (u : Code) :
    encloses (region b g u) (upper b g u) := by
  have hh (x : ℤ) : (span g x).has (nearest (x+1) (2^g)) :=
    ⟨nearMono (by positivity) (by omega),le_rfl⟩
  exact ⟨hh _,hh _⟩

noncomputable section
def standardPhases (N : ℕ) := phases orders (phaseBits N)
def ranges (N g : ℕ) (w : Bool) (k : LeafKey) (i : ℕ) :=
  fun a : Fin orders => region (inputBits N) g (kernel orders N w k i a.val)

theorem fitsAt {k : LeafKey}
    (ok : fitsRow matrixBits orders N g w k i (standardPhases N) = true)
    (hd : d < orders) (hj : j < d+1) (p : Bool) :
    projects (inputBits N + phaseBits N) (keepBits N) (Short.width N) i (d-j) p
      (ranges N g w k i) (phaseDigits N d) = true := by
  have hx := below ok hd
  have he := below hx hj
  simp only [tabGet _ _ (Fin.isLt _),inputEq,phaseEq,keepEq,standardPhases,
    readPhaseEq,Bool.and_eq_true] at he
  cases p
  · exact he.1
  · exact he.2

theorem guardedStep {k : LeafKey}
    (ok : fitsLeaf matrixBits orders N g w k (standardPhases N) = true)
    (hi : i < Short.width N) (p : Bool) (hd : d < orders) (hj : j < d+1) :
    step matrixBits orders N (atBits N g w) (standardPhases N) k p d j (i+1) =
      integerStep N k w p d j (i+1) := by
  classical
  by_cases hp : poleDigit N k (i+1)
  · rw [step,ite_eq_left ((Short.nearEq ..).mpr hp)]
    simp [integerStep,hp,increment]
  have hm := mt (Short.nearEq N k (i+1)).mp hp
  have hh := below ok hi
  rw [Bool.or_eq_true] at hh
  have hu := fitsAt (hh.resolve_left hm) hd hj p
  rw [step,ite_eq_right hm,standardPhases,readPhaseEq,inputEq,phaseEq,keepEq,
    integerStep,decide_eq_false hp]
  apply projectSame Fixed.sizePos (show 0 < Short.width N from (balanced N).pos) hu
  · intro a
    rw [atBits,upperSource,inputEq]
    exact upperInside .. 
  · intro a
    exact regionExact (kernelGood N k w _ hp a) _ _

theorem guardedColumn {k : LeafKey} (ok : fitsLeaf matrixBits orders N g w k (standardPhases N) = true)
    (p : Bool) (hd : d < orders) (hj : j < d+1) :
    column matrixBits orders N (atBits N g w) (standardPhases N) k p d j =
      (integerColumn N k w p d j).out := by
  unfold column integerColumn
  change _ = (Build.fill (0:VecZ) (fun i a => integerStep N k w p d j (i+1) + a) (Short.width N)).out
  generalize he : Short.width N = t
  have ht := le_of_eq he.symm
  clear he
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Build.fill,ih (by omega),guardedStep ok (show t < Short.width N by omega) p hd hj]


theorem guardedLeaf {k : LeafKey}
    (ok : fitsLeaf matrixBits orders N g w k (standardPhases N) = true) :
    leaf matrixBits orders N (atBits N g w) (standardPhases N) k = integerLeaf N w k := by
  rw [leaf,Short.tipsEq _ _ w]
  simp only [integerLeaf,Leaf.mk.injEq,true_and]
  apply congrArg Array.ofFn
  funext d
  apply congrArg Array.ofFn
  funext j
  exact Prod.ext (guardedColumn ok false d.isLt j.isLt) (guardedColumn ok true d.isLt j.isLt)

theorem guardedExact (ok : fitsCache N g w = true) : upperCache N g w = integerAll N w := by
  simp only [fitsCache,upperCache,build,Catalogue.bitsEq,cache,integerAll,
    phaseEq,verticalEq] at ok ⊢
  refine axisCongr ok fun a ha => ?_
  refine axisCongr ha fun b hb => ?_
  refine axisCongr hb fun c hc => ?_
  exact guardedLeaf hc

