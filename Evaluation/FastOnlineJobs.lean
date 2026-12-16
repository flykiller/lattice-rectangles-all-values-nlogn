import FastJobParts
import FastJobRange
import FastRegDomain
import FastDirectionSpec
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

open _root_.Rectangles.Analysis.Tree Finset
variable {D : ℕ} {x y : ℤ}

theorem focusRange (hs : s < grid N) (hn : 2^32 ≤ N) (hm : 0 < m) (hb : baseScale N ≤ m)
    (ht : m ≤ ceilingScale N) (hl : l ≤ r) (hr : r ≤ N.sqrt)
    (hw : r-l ≤ 2*Line.rad N*m) (hd : 0 < d)
    (hc : Nodal.closeTo N s m ((x:ℝ)/d)) :
    inRange N (dispatch N s m (packNear Build.Q Build.D
      (Level.fetch N (Box.model N) x d (Level.prepare N (Box.model N) s m l r))).data) := by
  classical
  have hk := ht.trans (Line.capBound N)
  have hN : 2 ≤ N := by omega
  unfold Level.prepare
  dsimp only
  by_cases hf : Strip.flat (Strip.chart N s m l r) = true
  · rw [ite_eq_left hf,Level.fetch]
    have hp : ∀ i ∈ rest N s m l r, i ≤ N.sqrt := by
      intro i hi
      exact (mem_Ioc.mp (memRest.mp hi).1).2.trans hr
    exact zeroRange (Strip.tipsSpec hm hk hw hf) hp (cellCap hs hk).1 (cellCap hs hk).2
  · have hh := mt (Strip.flatEq hm hk s l r).mpr hf
    have he := suitableBox (suitableFrom (readyFrom hn) hb) hr hw hh
    have ho := Nodal.orientFits (Nodal.tileFits hc hN hr hm hk he)
    have hq := Box.runEq hd hc hN hm ht (hl.trans hr) he
    have hu := directEq hd hc hN hm ht (hl.trans hr) he
    rw [ite_eq_right hf,fetchBox]
    dsimp only
    unfold Box.region at hu hq
    rw [hu,Box.orientEq N x hd,Strip.chartEq hm hk]
    rw [Box.orientEq N x hd,Strip.chartEq hm hk] at hq
    have hv := Box.excluded ho hq
    have hp : ∀ i ∈ Nodal.residualIndices N ((x:ℝ)/d)
        (Nodal.orientZ N ((x:ℝ)/d) (tileChart N s m l r)), i ≤ N.sqrt := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (ho.inside j (mem_filter.mp hj).1).2.1
    simp only [packNear,dispatch,onGrid,(cornersEq _ _ _).1]
    exact zeroRange hv hp (gridCap hs).1 (gridCap hs).2

theorem accessRange (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (ht : d ≤ (balanced N).top) (hr : e ≤ N.sqrt) (hv : d ∣ e)
    (hw : Line.spans N d D (localScale N d)) (t : BankZ) :
    inRange N (partJob N s d (shrinkPart N s
      (access N (Box.model N) (index N d D (Box.model N)) t s d D e).data)) := by
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  have hc : Nodal.closeTo N s (localScale N d) (Line.angle N s) := by
    intro i hi
    have he : Nodal.turns N (Line.angle N s) i = turns N s i := by
      unfold Nodal.turns Line.angle turns; ring
    rw [he]; exact driftBound (by omega) s hi hm
  rw [access]
  split
  · trivial
  · rename_i h
    have he : 0 < e := Nat.pos_of_ne_zero (fun hz => h (by simp [hz]))
    have hh : e-e/D*D ≤ 2*Line.rad N*localScale N d := by
      rw [← anchorEq h]
      exact hw e hr hv
    have hb : baseScale N ≤ localScale N d := le_max_left _ _
    have hl := Nat.div_mul_le_self e D
    have hz : ((s:ℤ):ℝ)/denominator N = Line.angle N s := by rw [Int.cast_natCast]; rfl
    have hc' := hc
    rw [← hz] at hc'
    have hq := focusRange hs hn hm hb (scaleCap hn ht) hl hr hh
      (show 0 < denominator N by unfold denominator; positivity) hc'
    simp only [shrinkPart,reduce,emitPart,partJob]
    rw [(gatherEq _ _ _ _ _).1]
    rw [← atCellEq _ hs hd he hr hv] at hq
    exact hq

theorem leafRange (hs : s < grid N) (hn : 2^32 ≤ N) (he : e ≤ N.sqrt) (w : Bool) :
    inRange N (leafJob N s e (slice (leaf N s (floorBlock (width N 2) e) (integerAll N w)).data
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
  have ht (k : LeafKey) : (putLeaf N w k).tips = tipsTable N k := (Build.fillSpec _ _ _).1
  let k := Nodal.leafKey N (Line.angle N s) l
  simp only [leafJob,slice,Series.get]

  rw [leafEq,integerAllEq,Fixed.fetchEq hn ha,ht,tipsTable,
    scanEq Tips.empty (tipsStepAt N k) (tipsAt N k) rfl (fun _ => rfl) hh]
  refine captureRange (Nodal.captureAll N (Line.angle N s) l (e-l)) ?_ (gridCap hs).1 (gridCap hs).2
  intro i hi
  have := (mem_Ioc.mp (mem_filter.mp hi).1).2
  omega

attribute [local irreducible] inRange leafJob
theorem sideRange (hn : 2^32 ≤ N) (hs : s < grid N) (he : e ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    orderedJobs N s e (Level.side N s e (readPrefix N s (model N b R w p) e).data) := by
  let L := balanced N
  let t := (model N b R w p).layers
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
    exact And.intro hu (And.intro hv (And.intro hx (leafRange hs hn he w)))

theorem intervalRange (hn : 2^32 ≤ N) (hs : s < grid N) (l r : ℕ) (hr : r ≤ N.sqrt)
    (b : ℕ) (w p : Bool) (R : ReadZ) :
    let a := model N b R w p
    let v := readInterval N s Build.Q Build.D a l r
    orderedJobs N s r v.data.1 ∧ orderedJobs N s (l-1) v.data.2 := by
  intro a v
  simp only [v,readInterval,withLeaves,extractRange]
  rw [Level.query]
  split
  · exact ⟨sideRange hn hs hr b w p R,sideRange hn hs (show l-1 ≤ N.sqrt by omega) b w p R⟩
  · simp only [finish,narrow,emit,orderedJobs,and_self]


