import FastLeafPhase
namespace Rectangles.Analysis.Digits.Fast.LeafBank
open Line Line.Fixed Safe Far
open CyclicRow (Exact natural cosine sine cosineEq sineEq)
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

abbrev Source := LeafKey → ℕ → ℕ → VecZ

def agrees (N : ℕ) (w : Bool) (f : Source) : Prop :=
  ∀ k i, ¬poleDigit N k i → ∀ a : Fin orders, f k i a.val = sourceDigits N k w i a

def phases (n b : ℕ) := Array.ofFn fun i : Fin n => phaseAt n b 1 i.val
def readPhase (n : ℕ) (t : Array VecZ) (d : ℕ) (a : Fin n) :=
  t.getD ((a.val*d)%n) 0

theorem readPhaseEq (N d : ℕ) :
    readPhase orders (phases orders (phaseBits N)) d = phaseDigits N d := by
  funext a
  rw [readPhase,phases,tabGet _ _ (Nat.mod_lt _ Fixed.sizePos)]
  change phaseAt orders (phaseBits N) 1 ((a.val*d)%orders) = _
  rw [phaseDigits,← phaseAtEq]
  simp only [phaseAt,mul_one,Nat.mod_mod]

def step (m n N : ℕ) (f : Source) (t : Array VecZ) (k : LeafKey) (p : Bool) (d j i : ℕ) :=
  if Short.near N k i then (0 : VecZ) else
    increment (inputWidth m n N + phaseWidth m n N) (keepWidth m n N) (Short.width N)
      i (d-j) p false (fun a : Fin n => f k i a.val) (readPhase n t d)

def column (m n N : ℕ) (f : Source) (t : Array VecZ) (k : LeafKey) (p : Bool) (d j : ℕ) :=
  (Build.fill (0:VecZ) (fun i a => step m n N f t k p d j (i+1) + a) (Short.width N)).out

def leaf (m n N : ℕ) (f : Source) (t : Array VecZ) (k : LeafKey) : Leaf :=
  ⟨Short.prefixes N k, Array.ofFn fun d : Fin n =>
    Array.ofFn fun j : Fin (d.val+1) =>
      (column m n N f t k false d j,column m n N f t k true d j)⟩

def cache (m n N : ℕ) (f : Source) : Cache :=
  let t := phases n (phaseWidth m n N)
  let y := Short.vertical N (Short.width N)
  axisStore (8193*Short.radius N^3) fun a =>
  axisStore 16385 fun b =>
  axisStore (16385*Short.radius N^5) fun c =>
  leaf m n N f t ((a,b),(c,y))

def build (N : ℕ) (f : Source) :=
  let m := Catalogue.bitsQ Catalogue.columns
  cache m (Nodal.stepsFor m+1) N f

variable {f : Source}

theorem stepEq (hf : agrees N w f) (k : LeafKey) (p : Bool) (d j i : ℕ) :
    step matrixBits orders N f (phases orders (phaseBits N)) k p d j i =
      integerStep N k w p d j i := by
  classical
  by_cases hp : poleDigit N k i
  · rw [step,ite_eq_left ((Short.nearEq ..).mpr hp)]
    simp [integerStep,hp,increment]
  · have hs : (fun a : Fin orders => f k i a.val) = sourceDigits N k w i := funext (hf k i hp)
    rw [step,ite_eq_right (mt (Short.nearEq ..).mp hp),hs,readPhaseEq,inputEq,phaseEq,keepEq,
      integerStep,decide_eq_false hp]
    rfl

theorem columnEq (hf : agrees N w f) (k : LeafKey) (p : Bool) (d j : ℕ) :
    column matrixBits orders N f (phases orders (phaseBits N)) k p d j =
      (integerColumn N k w p d j).out := by
  simp only [column,stepEq hf,integerColumn]
  rfl

theorem leafEq (hf : agrees N w f) (k : LeafKey) :
    leaf matrixBits orders N f (phases orders (phaseBits N)) k = integerLeaf N w k := by
  rw [leaf,Short.tipsEq _ _ w]
  simp only [columnEq hf,integerLeaf]

theorem verticalEq (N : ℕ) :
    Short.vertical N (Short.width N) = (leafDigit N (Line.leafB N 0)).2 := by
  simp only [Short.verticalEq,leafDigit,Line.leafB,phaseRate,Complex.mul_im,Complex.sub_im,
    Complex.intCast_im,Complex.natCast_im,Complex.natCast_re,sub_zero,mul_zero,zero_add]
  rfl

theorem buildEq (hf : agrees N w f) : build N f = integerAll N w := by
  unfold build
  dsimp only
  rw [Catalogue.orderEq,Catalogue.bitsEq]
  simp only [cache,phaseEq,verticalEq,leafEq hf,integerAll]
  rfl

end Rectangles.Analysis.Digits.Fast.LeafBank
