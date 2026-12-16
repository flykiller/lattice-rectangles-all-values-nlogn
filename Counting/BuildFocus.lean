import BuildBook
noncomputable section
namespace Rectangles.Analysis.Line.Build
open Finset Safe Far _root_.Rectangles.Analysis.Tree
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {N s m l r d D' b : ℕ} {u : ℝ} {w p : Bool} {T : Rows}

def box (N : ℕ) (t : Book) (u : ℝ) (C : ChartZ) (w p : Bool) :=
  let loc := locate N t C.s (addressZ C) (Nodal.digitsZ N u C)
  let a := loc.1
  let v := loc.2
  evaluate v a (weightZ N C p) w (growthR N) (diffZ N (Nodal.offZ N u C))
    (diffZ N (Nodal.slZ N u C)) (Nodal.scaleZ N u C) +
  Nodal.readTips (Nodal.targetRow N u w p) (Nodal.arrayRow N u w p)
    (Nodal.angle N u) (Nodal.reservedRead C a v.ranks v.reserved)

theorem boxEq (hcl : Nodal.closeTo N s m u) (hN : 2 ≤ N) (hm : 0 < m)
    (ht : m ≤ ceilingScale N) (hl : l ≤ N.sqrt) (he : enabled N s m l r) (w p : Bool) :
    let C := Nodal.orientZ N u (tileChart N s m l r)
    box N (book N) u C w p = Nodal.boxLookup N u C w p := by
  intro C
  obtain ⟨z,hz,h1,h2⟩ := Nodal.orientShape (u:=u) hm (ht.trans (capBound N)) he
  change C.s.A = _ at h1
  change C.s.B = _ at h2
  have ha : addressZ C = z := by
    rw [addressZ,h1,h2,Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide)]
  obtain ⟨hu,hv⟩ := Nodal.chartRange hcl hN hm ht hl he
  have hk : Nodal.digitsZ N u C ∈ keysZ N globalCap := mem_product.mpr ⟨digitMem hu,digitMem hv⟩
  let F := frame N z (Nodal.digitsZ N u C)
  have heq : frameAt N (addressZ C) (Nodal.digitsZ N u C) = some F := by
    rw [ha,frameAt,ite_eq_left ⟨hz,hk⟩]; rfl
  have htips : Nodal.reservedRead C (Nodal.prepare C.s) (concrete Q D (growthR N) C.s F).ranks
      (concrete Q D (growthR N) C.s F).reserved = Nodal.rankTips C F := slotTips C F (fields Q D (growthR N) F)
  rw [Nodal.boxLookup,heq,box,ha]
  simp only [locateEq hz h1 h2 hk,evaluateEq]
  rw [htips]

def focus (t : Book) (N s m l r : ℕ) (u : ℝ) (w p : Bool) :=
  if flatTile N s m l r then Nodal.rowLookup N s m l r u w p
  else box N t u (Nodal.orientZ N u (tileChart N s m l r)) w p

theorem focusEq (hn : 2^32 ≤ N) (hk : baseScale N ≤ m) (ht : m ≤ ceilingScale N)
    (hl : l ≤ r) (hr : r ≤ N.sqrt) (hd : r-l ≤ 2*rad N*m)
    (hc : Nodal.closeTo N s m u) (w p : Bool) :
    focus (book N) N s m l r u w p = Nodal.focus N s m l r u w p := by
  have hm : 0 < m := lt_of_lt_of_le (by unfold baseScale rad; positivity) hk
  unfold focus Nodal.focus
  split
  · rfl
  · rename_i h
    exact boxEq hc (by omega) hm ht (hl.trans hr) (suitableBox (suitableFrom (readyFrom hn) hk) hr hd h) w p

def readLevel (t : Book) (N s d D' m : ℕ) (w p : Bool) (T : Rows) (b : ℕ) :=
  if b/D'*D' = b then 0 else
    stackEval N s ((T.getD (b/d) #[]).getD (cellNumber N s m) []) +
      focus t N s m (b/D'*D') b (angle N s) w p

theorem levelBound (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (ht : d ≤ (balanced N).top) (hb : b ≤ N.sqrt) (hv : d ∣ b)
    (hw : spans N d D' (localScale N d)) (h : goodRows N d D' w p T) :
    ‖readLevel (book N) N s d D' (localScale N d) w p T b -
      Tree.segment (targetRow N s w p) (b/D'*D') b‖ ≤ wideTol N s := by
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  have hc : Nodal.closeTo N s (localScale N d) (angle N s) := by
    intro i hi
    have he : Nodal.turns N (angle N s) i = turns N s i := by unfold Nodal.turns angle turns; ring
    rw [he]; exact driftBound (by omega) s hi hm
  have hh : b-b/D'*D' ≤ 2*rad N*localScale N d := by
    by_cases he : b/D'*D' = b
    · simp [he]
    rw [← anchorEq he]
    exact hw b hb hv
  have heq := focusEq hn (show baseScale N ≤ localScale N d from le_max_left _ _)
    (scaleCap hn ht) (Nat.div_mul_le_self b D') hb hh hc w p
  simp only [readLevel,heq]
  exact Indexed.readAt hn hs hd ht hb hv hw h
end Rectangles.Analysis.Line.Build
