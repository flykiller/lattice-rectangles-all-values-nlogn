import FastLeafBank
import FastLeafBound
namespace Rectangles.Analysis.Digits.Fast.LeafPath
open Line Line.Fixed Safe Far _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}
open LeafBank (material)
attribute [local irreducible] LeafBank.material
noncomputable section

theorem tailBound (hN : 2^32 ≤ N) {e : ℕ} (he : e ≤ N.sqrt) (s : ℕ) (w p : Bool) :
    ‖tailRead N s w p (material N w) e -
      segment (targetRow N s w p) (start (leafM N) e) e‖ ≤ wideTol N s := by
  have ha := startLe (leafM N) e
  have hm : 0 < leafM N := (balanced N).pos
  have hh : e-start (leafM N) e ≤ leafM N := by
    unfold start
    have := Nat.mod_add_div (e-1) (leafM N)
    rw [Nat.mul_comm (leafM N)] at this
    have := Nat.mod_lt (e-1) hm
    omega
  have hu := LeafBank.leafError hN hh (l:=start (leafM N) e) (by omega) (Line.angle N s) w p
  rw [Nat.add_sub_of_le ha,Fixed.targetEq] at hu
  refine hu.trans (le_trans ?_ (tolWide N s))
  have hk : (1:ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have ht := Safe.totalPos N s
  have h1 : Line.margin N s ≤ Safe.tolerance N s := by
    unfold Line.margin Safe.tolerance
    apply div_le_div_of_nonneg_left (by unfold stepSize; positivity) (by positivity)
    nlinarith
  have h2 := (coeffBudget (by omega : 2 ≤ N) s).trans
    ((div_le_self (by unfold Line.margin stepSize; positivity) hk).trans h1)
  have h3 : stepSize (nodeBits N) ≤ stepSize (coeffBits N) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold nodeBits; omega))
  refine le_trans ?_ (le_trans h3 ((le_mul_of_one_le_left
    (by unfold stepSize; positivity) (by norm_num)).trans h2))
  exact (le_add_of_nonneg_left (by unfold stepSize; positivity)).trans_eq (splitBudget _ _)


def readyTables (R : Line.Reader) (N : ℕ) : TablesOut :=
  ⟨Line.both (fun w => Line.both (nodeBanks R N w)),Line.both (material N),Build.book N⟩

variable {R : Line.Reader}
theorem nodePrefixBound (hR : Line.precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    ‖Tree.read (balanced N) (Fixed.stagedStore (readyTables R N) N s w p) e - segment (targetRow N s w p) 0 e‖ ≤
      4*wideTol N s := by
  let L := balanced N
  have ha := (startLe L.top e).trans he
  have hb := (startLe L.mid e).trans he
  have hc := (startLe L.leaf e).trans he
  have h1 := Nat.le_of_dvd L.midPos L.divides
  have h2 := Nat.le_of_dvd L.topPos L.divides'
  have hd (d : ℕ) : d ∣ start d e := dvd_mul_left _ _
  obtain ⟨hl,hm,ht⟩ := nodeBanksOK hR hN w p
  have hu := Build.levelBound hN hs L.topPos le_rfl ha (hd _) (spanRoot N) ht
  rw [Nat.mul_zero] at hu
  have hv := Build.levelBound hN hs L.midPos h2 hb (hd _) (spanChild L.topPos (Line.levels N).2.1) hm
  have hx := Build.levelBound hN hs L.pos (h1.trans h2) hc (hd _) (spanChild L.midPos (Line.levels N).2.2.1) hl
  have hy := LeafPath.tailBound hN he s w p
  rw [← exactPrefix (balanced N)]
  unfold Tree.read
  split
  · have := Line.widePos N s; simp; positivity
  · simp only [Fixed.stagedStore,readyTables,bitExact]
    rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hu hv) hx) hy).trans_eq (by ring)
theorem nodeRange (hR : Line.precise N R) (hN : 2^32 ≤ N) (hs : s < grid N) (w p : Bool) (l r : ℕ) (hr : r ≤ N.sqrt) :
    ‖interval (balanced N) (Fixed.stagedStore (readyTables R N) N s w p) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*wideTol N s := by
  have ht := widePos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (LeafPath.nodePrefixBound hR hN hs w p hr)
      (LeafPath.nodePrefixBound hR hN hs w p (show l-1 ≤ N.sqrt by omega))).trans_eq (by ring))
  · simp; positivity


