import BuildSort
noncomputable section
namespace Rectangles.Analysis.Line.Build
open Finset Safe Far Nodal
open scoped Classical
variable {N A B n : ℕ}

-- Scanning a row emits the old sum and advances the accumulator.
def emitPrefix (g : FieldZ) : List VecZ → ℂ → Run (List ℂ)
  | [], s => ⟨[s],1⟩
  | x::xs,s =>
    let t := emitPrefix g xs (s+g x)
    ⟨s::t.out,t.cost+1⟩

theorem prefixSpec (g : FieldZ) (xs : List VecZ) (s : ℂ) :
    (emitPrefix g xs s).out = running g xs s ∧ (emitPrefix g xs s).cost = xs.length+1 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp only [emitPrefix,running,(ih (s+g x)).1,(ih (s+g x)).2,List.length_cons,and_self]

def splitRow (f : VecZ → Bool) : List VecZ → ℕ → Run (List ℕ × List VecZ)
  | [], a => ⟨([a],[]),1⟩
  | i::is,a =>
    let keep := f i
    let r := splitRow f is (if keep then a+1 else a)
    ⟨(a::r.out.1,if keep then i::r.out.2 else r.out.2),r.cost+1⟩

theorem splitSpec (f : VecZ → Bool) (xs : List VecZ) (a : ℕ) :
    (splitRow f xs a).out.1 = xs.scanl (fun k i => if f i then k+1 else k) a ∧
    (splitRow f xs a).out.2 = xs.filter f ∧ (splitRow f xs a).cost = xs.length+1 := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases h : f x <;> simp [splitRow,List.scanl_cons,h,(ih a).1,(ih a).2.1,(ih a).2.2,
      (ih (a+1)).1,(ih (a+1)).2.1,(ih (a+1)).2.2]

structure Slot where
  order : Array VecZ
  ranks : Array ℕ
  reserved : Array VecZ
  sums : Array (Array ℂ)

-- One sorted array serves every field and both rank arrays.
-- Include the initial enumeration and the copies to contiguous arrays.
def buildSlot (A B : ℕ) (c : OrderCode) (F : FrameZ) (G : Fin n → FieldZ) : Run Slot :=
  let perm := sortRun (gridBox A B) (surrogate B c)
  let q := splitRow (Nodal.mark F) perm.out 0
  let columns := fun i => emitPrefix (G i) perm.out 0
  ⟨⟨perm.out.toArray,q.out.1.toArray,q.out.2.toArray,Array.ofFn fun i => (columns i).out.toArray⟩,
    perm.cost + 2*perm.out.length + q.cost + q.out.1.length + q.out.2.length +
    ∑ i, ((columns i).cost + (columns i).out.length + 1)⟩

theorem slotEq (A B : ℕ) (c : OrderCode) (F : FrameZ) (G : Fin n → FieldZ) :
    (buildSlot A B c F G).out =
      ⟨(permZ A B c).toArray,(Nodal.counts (Nodal.mark F) (permZ A B c)).toArray,
       (Nodal.reservedList A B c F).toArray,Array.ofFn (fun i => columnZ A B (G i) c)⟩ := by
  simp only [buildSlot,(sortSpec _ _).1,show sortedByZ (gridBox A B) (surrogate B c) = permZ A B c from rfl, (splitSpec _ _ _).1,(splitSpec _ _ _).2.1,
    (prefixSpec _ _ _).1]
  rfl

theorem slotRead (s : SliceZ) (F : FrameZ) (G : Fin n → FieldZ) (i : Fin n) :
    let h := Nodal.prepare s
    let slot := (buildSlot s.A s.B h.code F G).out
    Nodal.cachedInterval h (slot.sums.getD i.val #[]) =
      intervalRead s.A s.B (G i) s.a s.b s.l s.r := by
  intro h slot
  unfold slot
  rw [slotEq]
  dsimp only
  rw [tabGet _ _ i.isLt]
  rfl

theorem slotTips (C : ChartZ) (F : FrameZ) (G : Fin n → FieldZ) :
    let h := Nodal.prepare C.s
    let slot := (buildSlot C.s.A C.s.B h.code F G).out
    Nodal.reservedRead C h slot.ranks slot.reserved = Nodal.rankTips C F := by
  intro h slot
  unfold slot
  rw [slotEq]
  rfl

theorem slotBound (A B : ℕ) (c : OrderCode) (F : FrameZ) (G : Fin n → FieldZ) :
    (buildSlot A B c F G).cost ≤
      (4*Nat.clog 2 (gridBox A B).card + 9 + 3*n)*((gridBox A B).card+1) := by
  have hp := (sortSpec (gridBox A B) (surrogate B c)).2
  have ht := Nodal.rankStorage A B c F
  simp only [List.size_toArray] at ht
  simp only [buildSlot,(sortSpec _ _).1,show sortedByZ (gridBox A B) (surrogate B c) = permZ A B c from rfl,(splitSpec _ _ _).2.2,(splitSpec _ _ _).1,
    (splitSpec _ _ _).2.1,(prefixSpec _ _ _).1,(prefixSpec _ _ _).2, runningSize,permLength,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold Nodal.reservedList Nodal.counts Nodal.mark at *
  linarith only [hp,ht,Nat.zero_le (n*(gridBox A B).card),Nat.zero_le n,Nat.zero_le (Nat.clog 2 (gridBox A B).card),
    Nat.zero_le (gridBox A B).card]

def dirRun (A B : ℕ) : Run (Array VecZ) :=
  let r := sortRun (directions A B) tilt
  ⟨r.out.toArray,r.cost + 2*r.out.length⟩

theorem dirEq (A B : ℕ) :
    (dirRun A B).out = (sortedByZ (directions A B) tilt).toArray := by
  simp only [dirRun,(sortSpec _ _).1]

theorem sizeDepth (hn : 2^32 ≤ N) (hs : (gridBox A B).card ≤ 192*rad N^2) :
    (directions A B).card ≤ 3*(gridBox A B).card ∧
    Nat.clog 2 (directions A B).card ≤ precision N ∧
    Nat.clog 2 (gridBox A B).card ≤ precision N := by
  have ht := Nodal.directionBudget hn hs
  have he := codesCard A B
  rw [orderCodes,card_product,show (univ : Finset Bool).card = 2 by decide] at he
  exact ⟨by omega,Nat.clog_mono_right 2 (show (directions A B).card ≤ N+2 by omega),
    Nat.clog_mono_right 2 (show (gridBox A B).card ≤ N+2 by omega)⟩

theorem dirBound (hn : 2^32 ≤ N) (hs : (gridBox A B).card ≤ 192*rad N^2) :
    (dirRun A B).cost ≤ (12*precision N+10)*((gridBox A B).card+1) := by
  obtain ⟨hc,hd,_⟩ := sizeDepth hn hs
  have he := (sortSpec (directions A B) tilt).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hd) 1) hc) 1)
  simp only [dirRun,(sortSpec _ _).1,sortedByZ,List.length_mergeSort,length_toList]
  linarith only [he,hc,Nat.zero_le (precision N),Nat.zero_le (gridBox A B).card]
end Rectangles.Analysis.Line.Build
