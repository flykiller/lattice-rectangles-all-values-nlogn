import Std

/- Lean 4.19.0. Discrete identities from Sections 2, 3, 4 and 7. -/
namespace Rectangles

abbrev Pair := Nat × Nat

def total {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + total xs f

theorem addSum {α : Type} (l : List α) (f g : α → Int) :
    total l f + total l g = total l (fun x => f x + g x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [total]; omega

theorem scale {α : Type} (l : List α) (c : Int) (f : α → Int) :
    c * total l f = total l (fun x => c * f x) := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => simp only [total, Int.mul_add, ih]

theorem exchange (l r : List Pair) (f : Pair → Pair → Int) :
    total l (fun p => total r (f p)) =
    total r (fun q => total l (fun p => f p q)) := by
  induction l with
  | nil =>
    simp only [total]
    induction r with
    | nil => rfl
    | cons x xs ih => simp only [total] at *; omega
  | cons x xs ih => simp only [total, ih, addSum]

def pairs (n : Nat) : List Pair :=
  (List.range (n+1)).flatMap fun a =>
    ((List.range a).filter (fun b => 0 < b)).map (fun b => (a,b))

def m (p q : Pair) := p.1*q.1 + p.2*q.2
def gap (p q : Pair) := (p.1-p.2)*(q.1-q.2)

def kernel (weighted : Bool) (n : Nat) (p q : Pair) : Int :=
  if m p q = n then (if weighted then (gap p q : Int) else 1) else 0

theorem symmetric (w : Bool) (n : Nat) (p q : Pair) :
    kernel w n p q = kernel w n q p := by
  unfold kernel m gap
  rw [Nat.mul_comm p.1, Nat.mul_comm p.2, Nat.mul_comm (p.1-p.2)]

def both (l : List Pair) (f : Pair → Pair → Int) :=
  total l (fun p => total l (f p))

/- D is the common denominator. Signed weights also work. -/
def mainPart (φ : Nat → Int) (f : Pair → Pair → Int) (p q : Pair) :=
  φ p.1 * f p q

def tailPart (K : Nat) (D : Int) (φ : Nat → Int) (f : Pair → Pair → Int)
    (p q : Pair) :=
  if p.1 ≤ K then (D - φ q.1) * f p q else 0

theorem splitCoeff (N K n : Nat) (bound : N < (K+1)*(K+1)) (hn : n ≤ N)
    (D : Int) (φ : Nat → Int) (full : ∀ i, i ≤ K → φ i = D) (w : Bool) :
    both (pairs n) (mainPart φ (kernel w n)) +
    both (pairs n) (tailPart K D φ (kernel w n)) =
    D * both (pairs n) (kernel w n) := by
  unfold both
  rw [exchange _ _ (mainPart φ (kernel w n)), addSum, scale]
  apply congrArg (total (pairs n))
  funext p
  rw [addSum, scale]
  apply congrArg (total (pairs n))
  funext q
  unfold mainPart tailPart
  rw [symmetric w n q p]
  by_cases hp : p.1 ≤ K
  · rw [ite_eq_left hp, Int.sub_mul]; omega
  rw [ite_eq_right hp, Int.add_zero]
  by_cases hq : q.1 ≤ K
  · rw [full _ hq]
  have h : (K+1)*(K+1) ≤ p.1*q.1 := Nat.mul_le_mul (Nat.lt_of_not_ge hp) (Nat.lt_of_not_ge hq)
  have ne : m p q ≠ n := by unfold m; omega
  simp [kernel, ne]

/- In (4) and (5), fix x and write the degree as ax+br.
   The shifted term has degree (a+b)x+b(r-x) for r ≥ x. -/
theorem cancelTail (x r : Nat) :
    ((1 : Int) - (if x ≤ r then 1 else 0) = if r < x then 1 else 0) ∧
    ((x : Int) - r + (if x < r then (r : Int) - x else 0) =
      if r < x then ((x-r : Nat) : Int) else 0) := by
  by_cases a : x ≤ r <;> by_cases b : r < x <;> by_cases c : x < r <;> simp only [a,b,c,ite_true,ite_false] <;> omega

theorem shiftDegree (a b x r : Nat) (h : x ≤ r) :
    (a+b)*x + b*(r-x) = a*x + b*r := by
  rw [Nat.add_mul, Nat.mul_sub]
  have := Nat.mul_le_mul_left b h
  omega

theorem intervalJ (j b K : Nat) (hj : 0 < j) :
    (1 ≤ b ∧ b < j-b ∧ j-b ≤ K) ↔
    (max 1 (j-K) ≤ b ∧ b ≤ (j-1)/2) := by omega

/- Rounding the sum of the two parts at a common scale. -/
theorem recover (s e target D : Int) (hd : 0 < D)
    (lo : -D < 2*(s+e-target*D)) (hi : 2*(s+e-target*D) < D) :
    (2*(s+e)+D)/(2*D) = target := by
  rw [Int.ediv_eq_iff_of_pos (by omega : 0 < 2*D)]
  rw [Int.mul_comm 2 D, ← Int.mul_assoc]
  omega

structure Moments where
  x0 : Int
  x1 : Int
  x2 : Int
  y0 : Int
  y1 : Int

def update (s : Moments) (m x y : Int) : Moments :=
  ⟨s.x0+x, s.x1+m*x, s.x2+m*m*x, s.y0+y, s.y1+m*y⟩

def value (s : Moments) (n : Int) :=
  n*n*s.x0 - 2*n*s.x1 + s.x2 + n*s.y0 - s.y1

theorem updateValue (s : Moments) (n m x y : Int) :
    value (update s m x y) n =
    value s n + ((n-m)*(n-m)*x + (n-m)*y) := by
  simp only [value, update, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm m n]
  omega

def scan (X Y : Nat → Int) : Nat → Moments
  | 0 => ⟨0,0,0,0,0⟩
  | k+1 => update (scan X Y k) (k+1 : Nat) (X (k+1)) (Y (k+1))

def direct (X Y : Nat → Int) (n : Int) : Nat → Int
  | 0 => 0
  | k+1 =>
    let d := n - ((k+1 : Nat) : Int)
    direct X Y n k + (d*d*X (k+1) + d*Y (k+1))

theorem momentsCorrect (X Y : Nat → Int) (n : Int) (k : Nat) :
    value (scan X Y k) n = direct X Y n k := by
  induction k with
  | zero => simp [value, scan, direct]
  | succ k ih => rw [scan, updateValue, ih, direct]

def baseline (n : Int) := n*(n-1)*(n-1)*(2*n-1)/6

def assemble (X Y : Nat → Int) (n : Nat) :=
  baseline n + value (scan X Y (n-1)) n

theorem assembleCorrect (X Y : Nat → Int) (n : Nat) :
    assemble X Y n = baseline n + direct X Y n (n-1) := by
  rw [assemble, momentsCorrect]

/- Expansion of (4) and (5) after reindexing. -/
def expanded (w : Bool) (n : Nat) (p q : Pair) : Int :=
  let x := q.1
  let r := q.2
  if m p q = n then
    if w then ((p.1-p.2 : Nat) : Int) *
      ((x : Int) - r + (if x < r then (r : Int)-x else 0))
    else 1 - (if x ≤ r then 1 else 0)
  else 0

theorem expandedCorrect (w : Bool) (n : Nat) (p q : Pair) :
    expanded w n p q = if q.2 < q.1 then kernel w n p q else 0 := by
  obtain ⟨h,g⟩ := cancelTail q.1 q.2
  simp only [expanded,h,g,kernel,gap,Int.natCast_mul]
  cases w <;> by_cases he : m p q = n <;> by_cases hl : q.2 < q.1 <;> simp [he,hl]

def square (n : Nat) : List Pair :=
  (List.range (n+1)).flatMap fun a =>
    ((List.range (n+1)).filter (fun b => 0 < b)).map (fun b => (a,b))

theorem filterRange (a k : Nat) (h : a ≤ k) :
    (List.range k).filter (fun b => decide (b < a)) = List.range a := by
  induction k with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ k ih =>
    by_cases he : a = k+1
    · subst a
      apply List.filter_eq_self.mpr
      intro b hb
      exact decide_eq_true (List.mem_range.mp hb)
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      simp [show ¬ k < a by omega]

theorem flatEq (l : List Nat) (f g : Nat → List Pair)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem triangle (n : Nat) :
    (square n).filter (fun q => decide (q.2 < q.1)) = pairs n := by
  unfold square pairs
  rw [List.filter_flatMap]
  apply flatEq
  intro a ha
  have h := List.mem_range.mp ha
  rw [List.filter_map, List.filter_filter]
  simp only [Function.comp_def, Bool.and_comm (decide (_ < a))]
  rw [← List.filter_filter, filterRange a (n+1) (by omega)]

theorem masked {α : Type} (l : List α) (f : α → Int) (test : α → Bool) :
    total l (fun x => if test x then f x else 0) = total (l.filter test) f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : test a <;> simp [List.filter,h,total,ih]

def combined (K n : Nat) (D : Int) (φ : Nat → Int) (w : Bool) :=
  both (pairs n) (mainPart φ (kernel w n)) +
    total (pairs n) (fun p => total (square n) (tailPart K D φ (expanded w n) p))

theorem combinedCorrect (N K n : Nat) (bound : N < (K+1)*(K+1)) (hn : n ≤ N)
    (D : Int) (φ : Nat → Int) (full : ∀ i, i ≤ K → φ i = D) (w : Bool) :
    combined K n D φ w = D * both (pairs n) (kernel w n) := by
  rw [← splitCoeff N K n bound hn D φ full w]
  unfold combined
  apply congrArg (_ + ·)
  unfold both
  apply congrArg (total (pairs n))
  funext p
  conv => rhs; arg 1; rw [← triangle n]
  rw [← masked]
  apply congrArg (total (square n))
  funext q
  unfold tailPart
  rw [expandedCorrect]
  by_cases h : q.2 < q.1 <;> simp [h]

/- Errors are measured in units of the numerator. -/
theorem roundCombined (N K n : Nat) (bound : N < (K+1)*(K+1)) (hn : n ≤ N)
    (D : Int) (hd : 0 < D) (φ : Nat → Int) (full : ∀ i, i ≤ K → φ i = D)
    (w : Bool) (s e : Int)
    (lo : -D < 2*(s+e-combined K n D φ w))
    (hi : 2*(s+e-combined K n D φ w) < D) :
    (2*(s+e)+D)/(2*D) = both (pairs n) (kernel w n) := by
  rw [combinedCorrect N K n bound hn D φ full w, Int.mul_comm D] at lo hi
  exact recover _ _ _ _ hd lo hi

theorem spans (a b x y : Nat) (ha : b ≤ a) (hx : y ≤ x) :
    a*x+b*y = a*y+b*x + (a-b)*(x-y) := by
  have t := Nat.mul_le_mul_left a hx
  have u := Nat.mul_le_mul_left b hx
  have v := Nat.mul_le_mul_right (x-y) ha
  rw [Nat.mul_sub, Nat.mul_sub] at v
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
  omega

theorem placements (a b x y n : Nat) (ha : b ≤ a) (hx : y ≤ x)
    (fits : a*x+b*y ≤ n) :
    (n-(a*x+b*y))*(n-(a*y+b*x)) =
    (n-(a*x+b*y))*(n-(a*x+b*y)) + (n-(a*x+b*y))*((a-b)*(x-y)) := by
  rw [← Nat.mul_add]
  have := spans a b x y ha hx
  congr 1
  omega

/- The degree inequalities in Appendix C.2 multiplied by eight. -/
theorem degrees (qA qB σ t : Nat)
    (row : (qA,qB,σ,t) = (7,12,7,40) ∨ (qA,qB,σ,t) = (7,9,7,40) ∨
           (qA,qB,σ,t) = (5,5,8,33) ∨ (qA,qB,σ,t) = (10,20,19,18)) :
    8*qA + 230 ≤ σ*(t+1) ∧ 8*qB + 190 ≤ σ*(t+1) := by
  simp only [Prod.mk.injEq] at row
  rcases row with h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> decide

#print axioms combinedCorrect
#print axioms roundCombined
#print axioms assembleCorrect
#print axioms placements
#print axioms degrees
end Rectangles
