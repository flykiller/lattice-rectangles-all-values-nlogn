import FastReaderCore
import FastChartSlots
import FastTransferStack
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N s m b : ℕ}

theorem cellEq (N t m : ℕ) : cell N t m = cellNumber N t m := by
  have hg : (Short.modulus N:ℝ) = grid N := by simp [Short.modulus,grid]
  have hq : 0 < Short.modulus N := by unfold Short.modulus; positivity
  have hx : (Strip.cellCount N m:ℝ) = (uniformPlan N m).J := by simp [Strip.cellCount,uniformPlan]
  have hf : ⌊(t:ℝ)/grid N * (uniformPlan N m).J⌋ =
      (t*Strip.cellCount N m)/Short.modulus N := by
    rw [← hg,← hx,div_mul_eq_mul_div,← Int.cast_natCast (R:=ℝ) t,← Int.cast_mul]
    exact floorRatio _ _ hq
  have h : (t*Strip.cellCount N m)/Short.modulus N = (cell N t m:ℤ) := by
    simp only [cell,Strip.cellCount,Short.modulus,Int.natCast_ediv,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
  rw [cellNumber,← Int.floor_toNat,hf,h,Int.toNat_natCast]

noncomputable def view (k : ℕ) (C : ChildZ) : Child :=
  C.map fun p => (p.1,p.2.map (fun v => v.map (decode k)))

def inheritZ (N t r : ℕ) : ChildZ → Pile
  | none => []
  | some (u,T) => (T.getD (r/u) #[]).getD (cell N t (localSize N u)) []

theorem inheritEq (k N t r : ℕ) (C : ChildZ) :
    decode k (inheritZ N t r C) = inheritedAt N t r (view k C) := by
  cases C with
  | none => rfl
  | some a =>
    rcases a with ⟨u,T⟩
    have he : localSize N u = localScale N u := rfl
    change decode k (inheritZ N t r (some (u,T))) =
      ((T.map (fun v => v.map (decode k))).getD (r/u) #[]).getD (cellNumber N t (localScale N u)) []
    simp only [inheritZ,cellEq,he,
      Array.getD_eq_getD_getElem?,Array.getElem?_map]
    cases T[r/u]? with
    | none => rfl
    | some row =>
      change decode k (row[cellNumber N t (localScale N u)]?.getD []) =
        (row.map (decode k))[cellNumber N t (localScale N u)]?.getD []
      rw [Array.getElem?_map]
      cases row[cellNumber N t (localScale N u)]? <;> rfl

def count (N d : ℕ) : ChildZ → ℕ
  | none => d/Short.width N
  | some _ => 1

def source (N a r : ℕ) : ChildZ → ℕ → Job
  | none => fun j => .whole (a+j*Short.width N) (a+(j+1)*Short.width N)
  | some (u,_) => fun _ => .focused (localSize N u) a r

def delta (N : ℕ) (R : ReadZ) (d t m l a r : ℕ) (w p : Bool) (C : ChildZ) : NodesZ :=
  let f := R t m w p
  fun i => (List.ofFn fun j : Fin (count N d C) => f (source N a r C j.val) i).sum -
    (f (.focused m l r) i - f (.focused m l a) i)

noncomputable def reader (b : ℕ) (R : ReadZ) : Line.Reader :=
  fun t m w p q => values b (R t m w p q)

theorem subEq (b : ℕ) (v w : VecZ) :
    unpack b (v-w) = unpack b v-unpack b w := by
  apply Complex.ext <;> simp [unpack,sub_div]

theorem deltaEq (b k N : ℕ) (R : ReadZ) (d t m l a r : ℕ) (w p : Bool) (C : ChildZ) :
    values b (delta N R d t m l a r w p C) =
      differenceV N (reader b R) d t m l a r w p (view k C) := by
  have h1 : count N d C = jobCount N d (view k C) := by cases C <;> rfl
  have h2 : source N a r C = jobAt N a r (view k C) := by cases C <;> rfl
  funext i
  simp only [values,delta,Fin.sum_ofFn,subEq,unpackSum,h2,differenceV,reader,
    Finset.sum_apply,Pi.sub_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => unpack b (R t m w p (jobAt N a r (view k C) j) i)) (count N d C),h1]

end Rectangles.Analysis.Digits.Fast.Transfer
