import BlockFinish
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D m u : ℕ} {w p : Bool} {T : Rows}

def reuseAt (N u d : ℕ) :=
  localScale N u ∣ localScale N d ∧ 40*localScale N u ≤ localScale N d

def advance (N u d D : ℕ) (w p : Bool) (T : Rows) :=
  materialize N d D (localScale N d) w p
    (if reuseAt N u d then fromRows N u (localScale N u) T else fromBase)

def rollBanks (N : ℕ) (w p : Bool) : Banks :=
  let L := balanced N
  let lo := materialize N L.leaf L.mid (localScale N L.leaf) w p fromBase
  let mi := advance N L.leaf L.mid L.top w p lo
  let hi := advance N L.mid L.top 0 w p mi
  ⟨hi,mi,lo⟩

def goodRows (N d D : ℕ) (w p : Bool) (T : Rows) :=
  ∃ xs : List ℕ, rowOK N d D (localScale N d) w p xs T

theorem scaleCap (hn : 2^32 ≤ N) (hd : d ≤ (balanced N).top) :
    localScale N d ≤ ceilingScale N :=
  max_le (le_min (scaleFacts hn).1 (le_max_right _ _)) (hd.trans (topBound (by omega)))

theorem advanceOK (hn : 2^32 ≤ N) (hd : 0 < d) (ht : d ≤ (balanced N).top)
    (hu : u ∣ d) (hv : d ∣ D) (hw : spans N d D (localScale N d))
    (hl : d ≤ 2*rad N*u) (h : goodRows N u d w p T) :
    goodRows N d D w p (advance N u d D w p T) := by
  obtain ⟨xs,hx⟩ := h
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  have hk := (scaleCap hn ht).trans (capBound N)
  have hN : 2 ≤ N := by omega
  unfold advance
  split
  · rename_i he
    have hp : 0 < localScale N u := (Nat.pos_of_dvd_of_pos hu hd).trans_le (le_max_right _ _)
    have hh := seedRows hN hd hu hp hk he.1 he.2
      (hl.trans (Nat.mul_le_mul_left _ (le_max_right _ _))) hx
    exact ⟨_,materializeOK hN hd hv hm hk hw hh⟩
  · exact ⟨_,materializeOK hN hd hv hm hk hw (seedBase N d _ w p)⟩

theorem spanChild (hD : 0 < D) (hh : D ≤ 2*rad N*d) : spans N d D (localScale N d) := by
  intro r _ _
  have hx := Nat.mod_add_div (r-1) D
  rw [mul_comm D] at hx
  have hy := Nat.mod_lt (r-1) hD
  exact le_trans (by unfold start; omega : r-start D r ≤ D)
    (hh.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

theorem spanRoot (N : ℕ) : spans N (balanced N).top 0 (localScale N (balanced N).top) :=
  fun _ hr _ => (Nat.sub_le _ _).trans (hr.trans
    ((levels N).1.trans (Nat.mul_le_mul_left _ (le_max_right _ _))))

theorem rollBanksOK (hn : 2^32 ≤ N) (w p : Bool) :
    let L := balanced N
    let B := rollBanks N w p
    goodRows N L.leaf L.mid w p B.low ∧ goodRows N L.mid L.top w p B.mid ∧
      goodRows N L.top 0 w p B.high := by
  intro L B
  obtain ⟨_,ht,hm,_⟩ := levels N
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hl : goodRows N L.leaf L.mid w p B.low :=
    ⟨_,materializeOK (by omega : 2 ≤ N) L.pos L.divides
      (L.pos.trans_le (le_max_right _ _)) ((scaleCap hn (h1.trans h2)).trans (capBound N))
      (spanChild L.midPos hm) (seedBase N L.leaf _ w p)⟩
  have hb : goodRows N L.mid L.top w p B.mid :=
    advanceOK hn L.midPos h2 L.divides L.divides' (spanChild L.topPos ht) hm hl
  exact ⟨hl,hb,advanceOK hn L.topPos le_rfl L.divides' (dvd_zero _) (spanRoot N) ht hb⟩

theorem readAt (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d) (ht : d ≤ (balanced N).top)
    (hb : b ≤ N.sqrt) (hv : d ∣ b) (hw : spans N d D (localScale N d))
    (h : goodRows N d D w p T) :
    ‖rollRead N s d D (localScale N d) w p T b -
      Tree.segment (targetRow N s w p) (b/D*D) b‖ ≤ wideTol N s := by
  obtain ⟨xs,hx⟩ := h
  have hh : b-b/D*D ≤ 2*rad N*localScale N d := by
    by_cases he : b/D*D = b
    · simp [he]
    rw [← anchorEq he]
    exact hw b hb hv
  exact rollReadBound hn (hd.trans_le (le_max_right _ _)) (scaleCap hn ht)
    (le_max_left _ _) hs hb hv hh hx

end Rectangles.Analysis.Line
