import FastPairCache
import FastTensorGroup
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {N d e : ℕ}

def weightBound (t : Chart e) (d : ℕ) (r : Row) (c : Array (Array Code)) :=
  t.n * ((cap t.n (weightAxis t.a d r)+1)*(cap t.n (kernelAxis t.a c)+1))

def atPrecision (t : Chart e) (d : ℕ) (r : Row) (c : Array (Array Code)) (M k : ℕ) : Code :=
  ⟨M,fun b => load (batch t.a t.n d b r c).data k⟩

def cacheBatch (t : Chart e) (d H : ℕ) (r : Row) (c : Array (Array Code)) : U d → Code :=
  let v := batch t.a t.n d H r c
  let M := weightBound t d r c
  fun u =>
    let k := address t (lower e u)
    Cached.stored (atPrecision t d r c M k) H (load v.data k)

-- The reference selector remains available for testing the old local charts.
inductive Method (e : ℕ) where
  | cycle (t : Chart e) (h : Valid t)
  | pair (t : Layout e) (h : LayoutOK t)
  | tensor

def referenceMethod (e : ℕ) : Method e :=
  if (CRT.bases e).length = 1 then
    match planFor e with
    | .cycle t h => .cycle t h
    | .pair t h => .pair t h
    | .direct => .tensor
  else .tensor

-- Use the same mixed-radix indexing and pass for every group. A single
-- cyclic factor has just one nontrivial axis. A binary factor can have two.
def method (e : ℕ) : Method e := .tensor

theorem uniformMethod (e : ℕ) : method e = .tensor := rfl

def dispatch (r : Row) (c : Array (Array Code)) (d H e : ℕ) : U d → Code :=
  match method e with
  | .tensor =>
    if he : 0 < e then
      let v := Tensor.cache he (fun i => atKey r (d/e * (i⁻¹ : U e).val.val)) (kernel c) H
      fun u => v (lower e u)
    else fun _ => num 0
  | .pair t _ =>
    let v := cachePair t (fun i => atKey r (d/e * (i⁻¹ : U e).val.val)) (kernel c) H
    fun u => v (lower e u)
  | .cycle t _ => cacheBatch t d H r c

def schedule (r : Row) (c : Array (Array Code)) (d H : ℕ) : U d → Code :=
  let fs := (factors d).map (dispatch r c d H)
  fun u => add r.head (combine fs fun f => f u)

theorem weightBoundSpec (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (ord w : Bool) (t : Chart e) (h : Valid t) (u : U d) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let c := coeffs N ord w
    ‖Poles.block d e (Poles.bucket ord N.sqrt (weights N) w d) (partner ord w) u‖ ≤
      (weightBound t d r c : ℝ) := by
  intro r c
  have hp := (mem_filter.mp he).2
  have hpos : 0 < e := by omega
  have hb : e < 4*N.sqrt :=
    lt_of_le_of_lt (Nat.le_of_dvd (mem_Ico.mp hd).1 (Nat.mem_divisors.mp (mem_filter.mp he).1).1)
      (mem_Ico.mp hd).2
  let X := fun v : U e => Poles.bucket ord N.sqrt (weights N) w d (liftIndex d v⁻¹)
  let Y := fun v : U e => partner ord w (primitivePhase v)
  have hx : ∀ i < t.n, Good (weightAxis t.a d r i) (X (t.a^i)) := by
    intro i _
    exact (shelfGood hn hd ord w).values _ (mem_Ico.mp (liftFacts he (t.a^i)⁻¹).1).2
  have hy : ∀ i < t.n, Good (kernelAxis t.a c i) (Y (t.a^i)) := by
    intro i _
    exact kernelGood ord w hp hb _
  obtain ⟨_,hk⟩ := h.right (restrictUnit e u)
  change ‖convolve X Y (restrictUnit e u)‖ ≤ _
  rw [← hk,← Blue.convert hpos h.cycle X Y, circle,weightBound]
  push_cast
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ range t.n, ((cap t.n (weightAxis t.a d r):ℝ)+1)*
    ((cap t.n (kernelAxis t.a c):ℝ)+1)) ?_ (by rw [sum_const,card_range,nsmul_eq_mul])
  apply sum_le_sum
  intro i hi
  rw [norm_mul]
  exact mul_le_mul ((asSignal hx).cap _ (mem_range.mp hi))
    ((asSignal hy).cap _ (Nat.mod_lt _ h.cycle.pos)) (norm_nonneg _) (by positivity)

theorem dispatchGood (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (ord w : Bool) (H : ℕ) (u : U d) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let c := coeffs N ord w
    Good (dispatch r c d H e u)
      (Poles.block d e (Poles.bucket ord N.sqrt (weights N) w d) (partner ord w) u) := by
  intro r c
  unfold dispatch
  cases method e with
  | tensor =>
      have hp := (mem_filter.mp he).2
      have hpos : 0 < e := by omega
      have hb : e < 4*N.sqrt :=
        lt_of_le_of_lt (Nat.le_of_dvd (mem_Ico.mp hd).1 (Nat.mem_divisors.mp (mem_filter.mp he).1).1)
          (mem_Ico.mp hd).2
      let X := fun v : U e => Poles.bucket ord N.sqrt (weights N) w d (liftIndex d v⁻¹)
      let Y := fun v : U e => partner ord w (primitivePhase v)
      rw [dite_eq_left hpos]
      exact Tensor.cacheGood (X:=X) (Y:=Y)
        (a:=fun i => atKey r (d/e * (i⁻¹ : U e).val.val)) (c:=kernel c)
        hpos
        (fun i => (shelfGood hn hd ord w).values _ (mem_Ico.mp (liftFacts he i⁻¹).1).2)
        (fun i => kernelGood ord w hp hb i) H (lower e u)
  | pair t h =>
      have hp := (mem_filter.mp he).2
      have hpos : 0 < e := by omega
      have hb : e < 4*N.sqrt :=
        lt_of_le_of_lt (Nat.le_of_dvd (mem_Ico.mp hd).1 (Nat.mem_divisors.mp (mem_filter.mp he).1).1)
          (mem_Ico.mp hd).2
      let X := fun v : U e => Poles.bucket ord N.sqrt (weights N) w d (liftIndex d v⁻¹)
      let Y := fun v : U e => partner ord w (primitivePhase v)
      exact cachePairGood (X:=X) (Y:=Y)
        (f:=fun i => atKey r (d/e * (i⁻¹ : U e).val.val)) (g:=kernel c)
        hpos h
        (fun i => (shelfGood hn hd ord w).values _ (mem_Ico.mp (liftFacts he i⁻¹).1).2)
        (fun i => kernelGood ord w hp hb i) H (lower e u)
  | cycle t h =>
    obtain ⟨hk,hu⟩ := h.right (restrictUnit e u)
    have ha := fun b => batchGood hn hd he h.cycle ord w b u hk hu
    have hl : lower e u = restrictUnit e u := rfl
    simp only [cacheBatch,hl]
    apply Cached.storedGood
    · constructor
      · exact weightBoundSpec hn hd he ord w t h u
      · intro b
        simp only [atPrecision]
        exact ha b
    · exact ha H

theorem combineMap {α β : Type} (l : List α) (f : α → β) (g : β → Code) :
    combine (l.map f) g = combine l (fun i => g (f i)) := by
  simp only [combine,List.length_map,List.map_map,Function.comp_def]

theorem scheduleGood (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (ord w : Bool) (H : ℕ)
    (u : U d) :
    Good (schedule ((shelf (Memo.build N) N ord w).getD d empty) (coeffs N ord w) d H u)
      (convolutionValue ord N.sqrt (weights N) w d u) := by
  simp only [schedule,combineMap,convolutionValue]
  apply (shelfGood hn hd ord w).head.plus
  exact summed (List.nodup_range.filter _) (factorsEq (mem_Ico.mp hd).1)
    (fun _ he => dispatchGood hn hd he ord w H u)

end Rectangles.Analysis.Digits.Fast.Machine
