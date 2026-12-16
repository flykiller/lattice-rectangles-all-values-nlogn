import FastReaderCore
import FastBlockCore
import FastLevelSlice
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}


open Series (Counted)
open Finset

noncomputable def leafResult (N s e : ℕ) (w p : Bool) (v : Slice) : ℂ :=
  let l := floorBlock (width N 2) e
  let u := Line.angle N s
  (match v.tips with
    | .empty => 0
    | .one i => Nodal.targetRow N u w p (l+i)
    | .many a b c => Nodal.arrayRow N u w p (extract (Nodal.angle N u) (l+a) (l+b) (l+c))) +
    ∑ d ∈ range Nodal.orders, ∑ j ∈ range (d+1),
      blend (displace N (Nodal.leafA N u l)) (displace N (Nodal.leafB N u)) d j *
        Short.decode N l p (item v d j)

theorem leafResultEq (N s e : ℕ) (w p : Bool) (T : Leaf) :
    leafResult N s e w p (slice T (e-floorBlock (width N 2) e) Nodal.orders).data =
      lastValue N s e w p T := by
  rw [leafResult,lastValue,farValue]
  apply congrArg₂ (· + ·)
  · rfl
  · refine sum_congr rfl fun d hd => sum_congr rfl fun j hj => ?_
    rw [itemEq T _ (mem_range.mp hd) (mem_range.mp hj)]
    rfl

theorem narrowCost (N e t : ℕ) (a : Option EndData) :
    (narrow N e t a).reads ≤ 1+2*t*(t+1) := by
  cases a with
  | none => exact Nat.zero_le _
  | some z => exact le_of_eq (sliceCount ..)

noncomputable def endpointValue (N s k e : ℕ) (w p : Bool) : Option Endpoint → ℂ
  | none => 0
  | some z =>
    piece N s (width N 4) k w p z.high + piece N s (width N 3) k w p z.mid +
      piece N s (width N 2) k w p z.low + leafResult N s e w p z.tail

theorem narrowEq (N s k e : ℕ) (w p : Bool) (a : Option EndData) :
    endpointValue N s k e w p (narrow N e Nodal.orders a).data = sumEnd N s k e w p a := by
  cases a with
  | none => rfl
  | some z => simp only [narrow,endpointValue,leafResultEq,sumEnd]

theorem leavesCost {a : PreparedZ} (h : ready a.layers) (N s t l r : ℕ) :
    (withLeaves N s t a l r).reads ≤ 1208+4*t*(t+1) := by
  let v := extractRange N s a l r
  have hh := Nat.add_le_add (Nat.add_le_add (extractionCost h N s l r)
    (narrowCost N r t v.data.1)) (narrowCost N (l-1) t v.data.2)
  exact hh.trans (le_of_eq (by ring))

theorem leavesSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    let a := model N b R w p
    let t := Nodal.orders
    let v := withLeaves N s t a l r
    let k := coeffBits N+2
    v.reads ≤ 1208+4*t*(t+1) ∧
    ‖(endpointValue N s k r w p v.data.1 - endpointValue N s k (l-1) w p v.data.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s := by
  intro a t v k
  constructor
  · exact leavesCost (a:=a) (Level.depth line b k N w p R) N s t l r
  · simp only [v,t,withLeaves,narrowEq]
    exact (extractionSpec hn hs hR l r hr w p).2

end Rectangles.Analysis.Digits.Fast.Level
