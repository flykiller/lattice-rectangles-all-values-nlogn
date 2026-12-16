import FastCyclicColumn
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Width
open Line Line.Fixed Line.ZTransform
open Tensor (Cap capOne capTwo capFour)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N n i j a b k t d w B e f r m : ℕ} {u v : Code}

-- Charge each actual call of nonneg. A different price may be substituted
-- once a machine implementation of the comparison is supplied.
abbrev Price := ℕ → Code → ℕ
def Allowed (price : Price) (w n m : ℕ) := ∀ u, Sign w n u → price n u ≤ m

def requested (n : ℕ) (u : Code) :=
  let v := (u.eval 3).1
  if 1 < v then 3 else if v < -1 then 3 else 3 + (depth n u+2)

theorem requestedBound (w n : ℕ) : Allowed requested w n (w+3) := by
  intro u h
  have := h.separation
  simp only [requested]
  split_ifs <;> omega

variable {price : Price}

def walkCost (price : Price) (n : ℕ) (u v : Code) : ℕ → ℤ → ℤ → ℕ
  | 0,_,_ => 0
  | k+1,l,r =>
    if l < r then
      let g := (l+r+1)/2
      price n (cmp u v g) +
        if nonneg n (cmp u v g) then walkCost price n u v k g r
        else walkCost price n u v k l (g-1)
    else 0

def scanCost (price : Price) (n d : ℕ) (u : Code) : ℕ → ℕ
  | 0 => 0
  | k+1 => price n (probe d u k) +
      if nonneg n (probe d u k) then scanCost price n d u k else 0

theorem walkBound {l r : ℤ} (h : Walk w n u v k l r) (hp : Allowed price w n m) :
    walkCost price n u v k l r ≤ k*m := by
  induction k generalizing l r with
  | zero => simp [walkCost]
  | succ k ih =>
    rw [Walk] at h
    rw [walkCost,Nat.succ_mul,add_comm (k*m) m]
    split
    · rename_i hlt
      rw [ite_eq_left hlt] at h
      dsimp only at h ⊢
      refine Nat.add_le_add (hp _ h.1) ?_
      have hh := h.2
      split
      · next hg => rw [ite_eq_left hg] at hh; exact ih hh
      · next hg => rw [ite_eq_right hg] at hh; exact ih hh
    · exact Nat.zero_le _

theorem scanBound (h : Scan w n d u k) (hp : Allowed price w n m) :
    scanCost price n d u k ≤ k*m := by
  induction k with
  | zero => simp [scanCost]
  | succ k ih =>
    rw [Scan] at h
    rw [scanCost,Nat.succ_mul,add_comm (k*m) m]
    refine Nat.add_le_add (hp _ h.1) ?_
    split
    · next ht => exact ih (h.2 ht)
    · exact Nat.zero_le _

def roundCost (price : Price) (n : ℕ) (u v : Code) (r : ℕ) :=
  walkCost price n u v (Nat.clog 2 (2*(r+1)+1)) (-(r:ℤ)-1) (r+1)

theorem roundBound (h : RoundFits w n u v r) (hp : Allowed price w n m) :
    roundCost price n u v r ≤ w*m :=
  (walkBound h.checks hp).trans (Nat.mul_le_mul_right _ h.steps)

def inverseCost (price : Price) (n N d : ℕ) (x : PairZ) :=
  let z := sizeArg n N x
  let b := places n N d x
  let c := num (d*2^b)
  scanCost price n d z (Nat.clog 2 (z.bound+1)) +
    roundCost price n (mul x.1 c) (mag x) (16*2^b) +
    roundCost price n (mul (sub (num 0) x.2) c) (mag x) (16*2^b)

variable {x : PairZ}

theorem inverseBound (h : InverseFits n N d x) (hp : Allowed price (limit n N) n m) :
    inverseCost price n N d x ≤ 3*(limit n N*m) := by
  have hs := scaleLo n N
  have hb : 90*scale n N + 1 ≤ limit n N := by
    rw [limit,Nat.mul_succ]
    omega
  have ha := (scanBound h.scaleTest.checks hp).trans
    (Nat.mul_le_mul_right _ (h.scaleTest.steps.trans hb))
  exact (Nat.add_le_add (Nat.add_le_add ha (roundBound h.realTest hp))
    (roundBound h.imagTest hp)).trans_eq (by ring)

def itemCost (price : Price) (n N d : ℕ) (x : PairZ) :=
  price n (sub (mul (num 16) (mag x)) (num (denom N ^ 2))) +
  if keep n (denom N) x then
    if d = 1 then inverseCost price n N (denom N) x
    else inverseCost price n N (denom N ^ 2) (square x)
  else 0

theorem itemBound (h : EntryFits n N x) (hp : Allowed price (limit n N) n m) (d : ℕ) :
    itemCost price n N d x ≤ (3*limit n N+1)*m := by
  rw [itemCost,add_mul,one_mul,mul_assoc,add_comm (3*(_*_))]
  apply Nat.add_le_add (hp _ h.cutoff)
  split
  · split
    · exact inverseBound h.plain hp
    · exact inverseBound h.squared hp
  · exact Nat.zero_le _

