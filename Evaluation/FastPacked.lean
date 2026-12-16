import FastBins

namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Raw := ℕ × (ℕ → VecZ)
def raw (a : Code) : Raw := (a.bound,a.eval)

def finish (n : ℕ) (u : Raw) : Code :=
  ⟨u.1,fun b => ZTransform.shrink (2^extra n) (u.2 (b+extra n))⟩

theorem rawSum (l : List Pair) (f : Pair → Code) :
    (l.map (fun p => raw (f p))).sum =
      ((l.map (fun p => (f p).bound)).sum,fun b => (l.map (fun p => (f p).eval b)).sum) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rfl

theorem finished (l : List Pair) (f : Pair → Code) :
    finish l.length (l.map (fun p => raw (f p))).sum = combine l f := by
  rw [rawSum]
  rfl

def gather (d : ℕ) (l : List Pair) (f g : Pair → Code) : Bins Raw :=
  fill d l (fun p => raw (f p)) (fun p => raw (g p))

def fixed (n : ℕ) (t : Bins Raw) := finish n t.fixed
def cell (n : ℕ) (t : Bins Raw) (k : ℕ) := finish n (t.cells.getD k 0)

theorem gatherSpec (d : ℕ) (l : List Pair) (f g : Pair → Code) :
    let b := gather d l f g
    b.cells.size = d ∧ b.ticks = l.length ∧
    fixed l.length b = combine l f ∧
    ∀ k < d, cell l.length b k = combine l (fun p => if slot d p = k then g p else num 0) := by
  unfold gather
  obtain ⟨hs,ht,hf,hr⟩ := fillSpec d l (fun p => raw (f p)) (fun p => raw (g p))
  refine ⟨hs,ht,?_,fun k hk => ?_⟩
  · rw [fixed,hf,finished]
  · rw [cell,hr k hk,← finished]
    have he (p : Pair) : (if slot d p = k then raw (g p) else 0) =
        raw (if slot d p = k then g p else num 0) := by
      split
      · rfl
      · simp [raw,num]
        rfl
    simp only [he]

def constantPart (ord w : Bool) (d a j : ℕ) :=
  if d ∣ a ∧ d ∣ j then
    if ord then second w a j 1 0 else first w a j 1 0
  else num 0

def variablePart (ord w : Bool) (d a j : ℕ) :=
  if d ∣ a then
    if d ∣ j then num 0
    else if ord then (if w then divide (num 1) (a^2) else num 0)
      else if w then divide (neg (num j)) (a^2) else divide (num 1) a
  else if d ∣ j ∧ ord = false then divide (num 1) j else num 0

noncomputable section
variable {a j d : ℕ}

theorem constantGood (ha : 0 < a) (hj : 0 < j) (ord w : Bool) (d : ℕ) :
    Good (constantPart ord w d a j) (fixedTerm ord w d a j) := by
  unfold constantPart fixedTerm
  split
  · have hh : primitivePhase (1 : U 1) = 1 := by
      simpa using (primitivePhaseOrder (show 0 < 1 by decide) (1 : U 1)).pow_eq_one
    have hz : Poles.val (1 : U 1) = 0 := by
      have := valBound (show 0 < 1 by decide) (1 : U 1)
      omega
    cases ord
    · simpa only [hh,hz,Poles.column,Bool.false_eq_true,ite_false] using
        goodFirst ha hj (show 0 < 1 by decide) (1 : U 1) w
    · simpa only [hh,hz,Poles.column,ite_true] using
        goodSecond ha hj (show 0 < 1 by decide) (1 : U 1) w
  · simpa using goodNum 0

theorem chooseGood {x y : Code} {u v : ℂ} (p : Prop) [Decidable p]
    (hx : Good x u) (hy : Good y v) : Good (if p then x else y) (if p then u else v) := by
  split <;> assumption

theorem variableGood (ha : 0 < a) (hj : 0 < j) (ord w : Bool) (d : ℕ) :
    Good (variablePart ord w d a j) (multiplier ord w d a j) := by
  have h0 : Good (num 0) 0 := by simpa using goodNum 0
  have h1 : Good (divide (num 1) a) (1/(a:ℂ)) := by simpa using (goodNum 1).divideNat ha
  have h2 : Good (divide (num 1) j) (1/(j:ℂ)) := by simpa using (goodNum 1).divideNat hj
  have h3 : Good (divide (num 1) (a^2)) (1/(a:ℂ)^2) := by
    simpa using (goodNum 1).divideNat (show 0 < a^2 by positivity)
  have h4 : Good (divide (neg (num j)) (a^2)) (-(j:ℂ)/(a:ℂ)^2) := by
    simpa using (goodNum j).negate.divideNat (show 0 < a^2 by positivity)
  unfold variablePart multiplier
  exact chooseGood (d ∣ a)
    (chooseGood (d ∣ j) h0 (chooseGood (ord = true) (chooseGood (w = true) h3 h0)
      (chooseGood (w = true) h4 h1))) (chooseGood (d ∣ j ∧ ord = false) h2 h0)

end
end Rectangles.Analysis.Digits.Fast.Machine
