import FastLeafRoute
namespace Rectangles.Analysis.Digits.Fast.LeafPath
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

open _root_.Rectangles.Analysis.Tree
open LeafBank (material)
variable {R : ReadZ}
noncomputable section

noncomputable def model (N b : ℕ) (R : ReadZ) (w p : Bool) :=
  make N (Box.model N) (Level.build line b (coeffBits N+2) N w p R) (material N w)

theorem prefixEq (hn : 2^32 ≤ N) (hs : s < grid N) (he : e ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    sumParts N s (coeffBits N+2) e w p (readPrefix N s (LeafPath.model N b R w p) e).data =
      Tree.read (balanced N) (Fixed.stagedStore (readyTables (reader b R) N) N s w p) e := by
  let L := balanced N
  let t := Level.build line b (coeffBits N+2) N w p R
  let k := coeffBits N+2
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  have hu := accessEq hn hs L.topPos le_rfl ((startLe L.top e).trans he) (hd _)
    (spanRoot N) k t.high w p
  have hv := accessEq hn hs L.midPos h2 ((startLe L.mid e).trans he) (hd _)
    (spanChild L.topPos (Line.levels N).2.1) k t.mid w p
  have hx := accessEq hn hs L.pos (h1.trans h2) ((startLe L.leaf e).trans he) (hd _)
    (spanChild L.midPos (Line.levels N).2.2.1) k t.low w p
  have hb : unpackLayers k t = nodeBanks (reader b R) N w p := Level.buildEq b N w p R
  have a : width N 4 = L.top := rfl
  have c : width N 3 = L.mid := rfl
  have f : width N 2 = L.leaf := rfl
  have g : floorBlock = start := rfl
  rw [readPrefix,Tree.read]
  split
  · rfl
  · simp only [LeafPath.model,make,precompute,sumParts,Fixed.stagedStore,
      readyTables,bitExact,← hb,unpackLayers,a,c,f,g]
    rw [hu,hv,hx]
    exact congrArg (_ + ·) (lastEq N s e w p (material N w))

theorem intervalError (hn : 2^32 ≤ N) (hs : s < grid N) (hR : Line.precise N (reader b R))
    (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    ‖answer N s (coeffBits N+2) l r w p (LeafPath.model N b R w p) -
      sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s := by
  have hh := LeafPath.nodeRange hR hn hs w p l r hr
  rw [answer,Level.query]
  unfold Tree.interval at hh
  split
  · next h =>
    dsimp only
    rw [LeafPath.prefixEq hn hs hr,LeafPath.prefixEq hn hs (show l-1 ≤ N.sqrt by omega)]
    rwa [ite_eq_left h] at hh
  · next h =>
    rw [ite_eq_right h] at hh
    simpa only [sumParts,sub_zero] using hh

theorem extractionSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    let a := LeafPath.model N b R w p
    let v := extractRange N s a l r
    let k := coeffBits N+2
    v.reads ≤ 1206 ∧
    ‖(sumEnd N s k r w p v.data.1 - sumEnd N s k (l-1) w p v.data.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s := by
  intro a v k
  constructor
  · exact extractionCost (a:=a) (Level.depth line b k N w p R) N s l r
  · simp only [v,extractRange,sumEndEq]
    exact LeafPath.intervalError hn hs hR l r hr w p


theorem leavesSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    let a := LeafPath.model N b R w p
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
    exact (LeafPath.extractionSpec hn hs hR l r hr w p).2


theorem readIntervalSpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) :
    let a := LeafPath.model N b R w p
    let v := readInterval N s Build.Q Build.D a l r
    let k := coeffBits N+2
    v.reads ≤ readCap Build.Q Build.D ∧
    ‖(bundleValue N s k r w p v.data.1 - bundleValue N s k (l-1) w p v.data.2) -
      Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤ 8*wideTol N s := by
  intro a v k
  constructor
  · exact readIntervalCost (a:=a) (Level.depth line b k N w p R) N s Build.Q Build.D l r
  · simp only [v,readInterval,emitValue]
    exact (LeafPath.leavesSpec hn hs hR l r hr w p).2
