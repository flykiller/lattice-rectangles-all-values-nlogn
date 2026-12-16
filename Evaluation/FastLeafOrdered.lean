import FastOnlineJobs
import FastDirectionBatch
import FastLeafBound
namespace Rectangles.Analysis.Digits.Fast.LeafPath
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

open _root_.Rectangles.Analysis.Tree Finset
open LeafBank (material stored)
open Online (captureRange inRange orderedJobs accessRange gridCap)
variable {D : ℕ}
theorem savedTips (N : ℕ) (w : Bool) (k : LeafKey) :
    (stored N w k).tips = tipsTable N k := by
  change Short.prefixes N k = _
  rw [Short.tipsEq _ _ w,integerLeaf]
  exact (Build.fillSpec _ _ _).1

noncomputable def computedTree (N b : ℕ) (R : ReadZ) (w p : Bool) :=
  Level.make N (Direction.store N Direction.table)
    (Level.build Transfer.line b (coeffBits N+2) N w p R) (material N w)

noncomputable def target (N b : ℕ) (R : ReadZ) (w p : Bool) :=
  make N (Box.model N) (Level.build line b (coeffBits N+2) N w p R) (material N w)

theorem leafProper (hn : 2^32 ≤ N) (he : e ≤ N.sqrt) (s : ℕ) (w : Bool) :
    proper (leafJob N s e (slice (Level.leaf N s (floorBlock (width N 2) e) (material N w)).data
      (e-floorBlock (width N 2) e) Nodal.orders).data) := by
  classical
  let l := floorBlock (width N 2) e
  have ha : l ≤ N.sqrt := (startLe (leafM N) e).trans he
  have hm : 0 < leafM N := (balanced N).pos
  have hh : e - l ≤ leafM N := by
    change e-start (leafM N) e ≤ leafM N
    unfold start
    have := Nat.mod_add_div (e-1) (leafM N)
    rw [Nat.mul_comm (leafM N)] at this
    have := Nat.mod_lt (e-1) hm
    omega
  let k := Nodal.leafKey N (Line.angle N s) l
  simp only [leafJob,slice,Series.get]

  rw [Level.leafEq,LeafBank.fetchEq hn ha,savedTips,tipsTable,
    scanEq Tips.empty (tipsStepAt N k) (tipsAt N k) rfl (fun _ => rfl) hh]
  apply fromCapture (Nodal.captureAll N (Line.angle N s) l (e-l))
  intro i hi
  exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hi).1).1

theorem leafRange (hs : s < grid N) (hn : 2^32 ≤ N) (he : e ≤ N.sqrt) (w : Bool) :
    inRange N (leafJob N s e (slice (Level.leaf N s (floorBlock (width N 2) e) (material N w)).data
      (e-floorBlock (width N 2) e) Nodal.orders).data) := by
  classical
  let l := floorBlock (width N 2) e
  have ha : l ≤ N.sqrt := (startLe (leafM N) e).trans he
  have hm : 0 < leafM N := (balanced N).pos
  have hh : e - l ≤ leafM N := by
    change e-start (leafM N) e ≤ leafM N
    unfold start
    have := Nat.mod_add_div (e-1) (leafM N)
    rw [Nat.mul_comm (leafM N)] at this
    have := Nat.mod_lt (e-1) hm
    omega
  let k := Nodal.leafKey N (Line.angle N s) l
  simp only [leafJob,slice,Series.get]

  rw [Level.leafEq,LeafBank.fetchEq hn ha,savedTips,tipsTable,
    scanEq Tips.empty (tipsStepAt N k) (tipsAt N k) rfl (fun _ => rfl) hh]
  refine captureRange (Nodal.captureAll N (Line.angle N s) l (e-l)) ?_ (gridCap hs).1 (gridCap hs).2
  intro i hi
  have := (mem_Ioc.mp (mem_filter.mp hi).1).2
  omega


attribute [local irreducible] proper inRange leafJob
theorem sideProper (hn : 2^32 ≤ N) (hs : s < grid N) (he : e ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    orderly N s e (Level.side N s e (readPrefix N s (LeafPath.target N b R w p) e).data) := by
  let L := balanced N
  let t := (LeafPath.target N b R w p).layers
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  have hu := accessProper hn hs L.topPos le_rfl ((startLe L.top e).trans he) (hd _)
    (spanRoot N) t.high
  have hv := accessProper hn hs L.midPos h2 ((startLe L.mid e).trans he) (hd _)
    (spanChild L.topPos (Line.levels N).2.1) t.mid
  have hx := accessProper hn hs L.pos (h1.trans h2) ((startLe L.leaf e).trans he) (hd _)
    (spanChild L.midPos (Line.levels N).2.2.1) t.low
  rw [readPrefix]
  split
  · simp only [Level.side,finish,narrow,emit,orderly]
  · simp only [Level.side,finish,narrow,emit,orderly]
    exact And.intro hu (And.intro hv (And.intro hx (LeafPath.leafProper hn he s w)))

theorem intervalProper (hn : 2^32 ≤ N) (hs : s < grid N) (l r : ℕ) (hr : r ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    let a := LeafPath.target N b R w p
    let v := readInterval N s Build.Q Build.D a l r
    orderly N s r v.data.1 ∧ orderly N s (l-1) v.data.2 := by
  intro a v
  simp only [v,readInterval,withLeaves,extractRange]
  rw [Level.query]
  split
  · exact ⟨LeafPath.sideProper hn hs hr b w p R,LeafPath.sideProper hn hs (show l-1 ≤ N.sqrt by omega) b w p R⟩
  · simp only [finish,narrow,emit,orderly,and_self]

theorem sideRange (hn : 2^32 ≤ N) (hs : s < grid N) (he : e ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    orderedJobs N s e (Level.side N s e (readPrefix N s (LeafPath.target N b R w p) e).data) := by
  let L := balanced N
  let t := (LeafPath.target N b R w p).layers
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  have hu := accessRange hn hs L.topPos le_rfl ((startLe L.top e).trans he) (hd _)
    (spanRoot N) t.high
  have hv := accessRange hn hs L.midPos h2 ((startLe L.mid e).trans he) (hd _)
    (spanChild L.topPos (Line.levels N).2.1) t.mid
  have hx := accessRange hn hs L.pos (h1.trans h2) ((startLe L.leaf e).trans he) (hd _)
    (spanChild L.midPos (Line.levels N).2.2.1) t.low
  rw [readPrefix]
  split
  · simp only [Level.side,finish,narrow,emit,orderedJobs]
  · simp only [Level.side,finish,narrow,emit,orderedJobs]
    exact And.intro hu (And.intro hv (And.intro hx (LeafPath.leafRange hs hn he w)))

theorem intervalRange (hn : 2^32 ≤ N) (hs : s < grid N) (l r : ℕ) (hr : r ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    let a := LeafPath.target N b R w p
    let v := readInterval N s Build.Q Build.D a l r
    orderedJobs N s r v.data.1 ∧ orderedJobs N s (l-1) v.data.2 := by
  intro a v
  simp only [v,readInterval,withLeaves,extractRange]
  rw [Level.query]
  split
  · exact ⟨LeafPath.sideRange hn hs hr b w p R,LeafPath.sideRange hn hs (show l-1 ≤ N.sqrt by omega) b w p R⟩
  · simp only [finish,narrow,emit,orderedJobs,and_self]
