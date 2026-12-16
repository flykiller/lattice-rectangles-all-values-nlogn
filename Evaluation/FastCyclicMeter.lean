import FastCyclicTotal
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

-- One execution returns the value, the number of comparisons, and the sum
-- of the precision arguments supplied by nonneg to Code.eval.
structure Measured (α : Type) where
  value : α
  count : ℕ
  bits : ℕ

def step {α β : Type} (x : Measured α) (y : Measured β) : Measured β :=
  ⟨y.value,x.count+y.count,x.bits+y.bits⟩

def test (n : ℕ) (u : Code) : Measured Bool :=
  let v := (u.eval 3).1
  if 1 < v then ⟨true,1,3⟩ else if v < -1 then ⟨false,1,3⟩ else
    let b := depth n u+2
    ⟨decide (-1 ≤ (u.eval b).1),1,3+b⟩

theorem testEq (n : ℕ) (u : Code) :
    test n u = ⟨nonneg n u,1,requested n u⟩ := by
  simp only [test,nonneg,requested]
  split_ifs <;> rfl

def locateM (n : ℕ) (u v : Code) : ℕ → ℤ → ℤ → Measured ℤ
  | 0,l,_ => ⟨l,0,0⟩
  | k+1,l,r =>
    if l < r then
      let g := (l+r+1)/2
      let t := test n (cmp u v g)
      step t (if t.value then locateM n u v k g r else locateM n u v k l (g-1))
    else ⟨l,0,0⟩

def firstM (n d : ℕ) (u : Code) : ℕ → Measured ℕ
  | 0 => ⟨0,0,0⟩
  | k+1 =>
      let t := test n (probe d u k)
      step t (if t.value then firstM n d u k else ⟨k+1,0,0⟩)

def one : Price := fun _ _ => 1

theorem locateMEq (n : ℕ) (u v : Code) (k : ℕ) (l r : ℤ) :
    locateM n u v k l r =
      ⟨locate (fun x => nonneg n (cmp u v x)) k l r,walkCost one n u v k l r,
        walkCost requested n u v k l r⟩ := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    simp only [locateM,locate,walkCost,testEq,ih]
    split_ifs <;> rfl

theorem firstMEq (n d : ℕ) (u : Code) (k : ℕ) :
    firstM n d u k =
      ⟨first (fun i => nonneg n (probe d u i)) k,scanCost one n d u k,
        scanCost requested n d u k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [firstM,first,scanCost,testEq,ih]
    split_ifs <;> rfl

def nearestM (n : ℕ) (u v : Code) (m : ℕ) :=
  locateM n u v (Nat.clog 2 (2*(m+1)+1)) (-(m:ℤ)-1) (m+1)

theorem nearestMEq (n : ℕ) (u v : Code) (m : ℕ) :
    nearestM n u v m = ⟨nearest n u v m,roundCost one n u v m,roundCost requested n u v m⟩ :=
  locateMEq _ _ _ _ _ _

def reciprocalM (n N d : ℕ) (x : PairZ) : Measured Series.Fraction :=
  let z := sizeArg n N x
  let b := firstM n d z (Nat.clog 2 (z.bound+1))
  let c := num (d*2^b.value)
  let re := nearestM n (mul x.1 c) (mag x) (16*2^b.value)
  let im := nearestM n (mul (sub (num 0) x.2) c) (mag x) (16*2^b.value)
  ⟨Parts.dyadic b.value (re.value,im.value),b.count+re.count+im.count,b.bits+re.bits+im.bits⟩

theorem reciprocalMEq (n N d : ℕ) (x : PairZ) :
    reciprocalM n N d x =
      ⟨reciprocal n N d x,inverseCost one n N d x,inverseCost requested n N d x⟩ := by
  simp only [reciprocalM,firstMEq,nearestMEq]
  rfl

def itemM (n N d : ℕ) (x : PairZ) : Measured Series.Fraction :=
  let t := test n (sub (mul (num 16) (mag x)) (num (denom N ^ 2)))
  step t (if t.value then
    if d = 1 then reciprocalM n N (denom N) x
    else reciprocalM n N (denom N ^ 2) (square x)
    else ⟨Parts.integer 0,0,0⟩)

theorem itemMEq (n N d : ℕ) (x : PairZ) :
    itemM n N d x = ⟨item n N (denom N) d x,itemCost one n N d x,itemCost requested n N d x⟩ := by
  have ht : (test n (sub (mul (num 16) (mag x)) (num (denom N ^ 2)))).value =
      keep n (denom N) x := by rw [testEq]; rfl
  simp only [itemM,ht,reciprocalMEq,item,itemCost]
  split_ifs <;> rw [testEq] <;> rfl

def sampleM (n N a i j d k t : ℕ) := itemM n N d (coord n N a i j k t)

theorem sampleMEq (n N a i j d k t : ℕ) :
    sampleM n N a i j d k t = ⟨sample n N a i j d k t,
      itemCost one n N d (coord n N a i j k t),
      itemCost requested n N d (coord n N a i j k t)⟩ :=
  itemMEq _ _ _ _

