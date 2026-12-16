import FastReaderCore
import FastFarCore
import FastBlockCore
import FastLevelFar
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

open Series (Counted)

noncomputable def piece (N s d k : ℕ) (w p : Bool) : Option Reduced → ℂ
  | none => 0
  | some z => unpack k z.value / (Short.modulus N:ℂ)^94 +
      Level.evaluate N s (localScale N d) (Line.angle N s) w p z.near

theorem pieceEq (N s d k : ℕ) (w p : Bool) (x : Option Part) :
    piece N s d k w p (reduce N s x).data = partValue N s d k w p x := by
  cases x with
  | none => rfl
  | some z => simp only [piece,reduce,partValue,(combineEq N s k z.far).1]

theorem reduceCost {h : ℕ} {t : BankZ} (hb : Bounded h t)
    (N : ℕ) (T : Box.Store) (H : Index) (s d D e : ℕ) :
    (reduce N s (access N T H t s d D e).data).reads ≤ 94*h := by
  rw [access]
  split
  · exact Nat.zero_le _
  · let i := Transfer.cell N s (localSize N d)
    change (combine N s ((t.getD (e/d) #[]).getD i [])).reads ≤ _
    rw [(combineEq _ _ 0 _).2]
    exact Nat.mul_le_mul_left _ (hb _ _).1

def ready (t : Layers) := Bounded 1 t.low ∧ Bounded 2 t.mid ∧ Bounded 3 t.high

theorem finishCost {a : PreparedZ} (h : ready a.layers) (N s e : ℕ) :
    (finish N s (readPrefix N s a e).data).reads ≤ 564 := by
  rw [readPrefix]
  split
  · exact Nat.zero_le _
  · dsimp only [finish]
    exact Nat.add_le_add (Nat.add_le_add (reduceCost h.2.2 ..) (reduceCost h.2.1 ..)) (reduceCost h.1 ..)

theorem extractionCost {a : PreparedZ} (h : ready a.layers) (N s l r : ℕ) :
    (extractRange N s a l r).reads ≤ 1206 := by
  have hh : (finish N s (query N s a l r).data.1).reads +
      (finish N s (query N s a l r).data.2).reads ≤ 1128 := by
    rw [query]
    split
    · exact Nat.add_le_add (finishCost h N s r) (finishCost h N s (l-1))
    · exact Nat.zero_le _
  rw [extractRange]
  dsimp only
  rw [Nat.add_assoc]
  exact Nat.add_le_add (queryCost ..) hh

noncomputable def sumEnd (N s k e : ℕ) (w p : Bool) : Option EndData → ℂ
  | none => 0
  | some z =>
    piece N s (width N 4) k w p z.high + piece N s (width N 3) k w p z.mid +
      piece N s (width N 2) k w p z.low + lastValue N s e w p z.tail

theorem sumEndEq (N s k e : ℕ) (w p : Bool) (z : Option Pieces) :
    sumEnd N s k e w p (finish N s z).data = sumParts N s k e w p z := by
  cases z with
  | none => rfl
  | some a => simp only [sumEnd,finish,pieceEq,sumParts]

theorem extractionSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    let a := model N b R w p
    let v := extractRange N s a l r
    let k := coeffBits N+2
    v.reads ≤ 1206 ∧
    ‖(sumEnd N s k r w p v.data.1 - sumEnd N s k (l-1) w p v.data.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s := by
  intro a v k
  constructor
  · exact extractionCost (a:=a) (Level.depth line b k N w p R) N s l r
  · simp only [v,extractRange,sumEndEq]
    exact intervalError hn hs hR l r hr w p

end Rectangles.Analysis.Digits.Fast.Level
