import Mathlib.Algebra.Order.Floor.Semifield
import LocalShare
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s m d l r : ℕ}

def bins (N m : ℕ) := 16*N.sqrt*m
def representative (N m a : ℕ) := (a*grid N + bins N m - 1)/bins N m

theorem binIndex (N s m : ℕ) : cellNumber N s m = s*bins N m / grid N := by
  unfold cellNumber uniformPlan bins
  dsimp only
  rw [← Nat.floor_div_eq_div (K:=ℝ)]
  push_cast
  congr 1
  ring

theorem binRange (hs : s < grid N) (hb : 0 < bins N m) : cellNumber N s m < bins N m := by
  rw [binIndex,Nat.div_lt_iff_lt_mul (by omega : 0 < grid N),mul_comm (bins N m)]
  exact Nat.mul_lt_mul_of_pos_right hs hb

theorem representativeEq (hb : 0 < bins N m) (s : ℕ) :
    cellNumber N (representative N m (cellNumber N s m)) m = cellNumber N s m := by
  let B := bins N m
  change 0 < B at hb
  let G := grid N
  let a := cellNumber N s m
  let q := representative N m a
  have hg : 0 < G := by unfold G grid; positivity
  have ha : a*G ≤ s*B := (Nat.le_div_iff_mul_le hg).mp (binIndex N s m).le
  have hq : q ≤ s := by
    apply Nat.le_of_lt_succ
    change (a*G+B-1)/B < s+1
    rw [Nat.div_lt_iff_lt_mul hb,add_mul,one_mul]
    change 0 < B at hb
    omega
  have hl : a*G ≤ q*B := by
    have hu : (a*G+B-1)/B < q+1 := Nat.lt_succ_self _
    rw [Nat.div_lt_iff_lt_mul hb,add_mul,one_mul] at hu
    omega
  rw [binIndex]
  exact le_antisymm ((Nat.div_le_div_right (Nat.mul_le_mul_right B hq)).trans
    (binIndex N s m).ge) ((Nat.le_div_iff_mul_le hg).mpr hl)

def buildRows (N d : ℕ) (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ) :=
  let m := localScale N d
  Array.ofFn fun i : Fin (N.sqrt/d) =>
    let b := (i.val+1)*d
    Array.ofFn fun j : Fin (bins N m) =>
      farData N (representative N m j.val) m (left b) b w p ds

def bankReadZ (N d : ℕ) (bank : Array (Array Stack)) (s b : ℕ) :=
  (bank.getD (b/d-1) #[]).getD (cellNumber N s (localScale N d)) []

theorem slotsExact (N d : ℕ) (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ) :
    let T := buildRows N d left w p ds
    ∑ i ∈ range T.size, (T.getD i #[]).size = localSlots N d := by
  intro T
  have ht : T.size = N.sqrt/d := by simp [T,buildRows]
  rw [ht]
  have hi (i : ℕ) (h : i ∈ range (N.sqrt/d)) :
      (T.getD i #[]).size = bins N (localScale N d) := by
    have hu := mem_range.mp h
    simp [T,buildRows,Array.getD_eq_getD_getElem?,hu]
  rw [sum_congr rfl hi,sum_const,card_range,smul_eq_mul]
  rfl

theorem bankReadZExact (hn : 2 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (left : ℕ → ℕ) (w p : Bool) (ds : List ℕ)
    (hdiv : ∀ i ∈ ds, i ∣ localScale N d)
    {b : ℕ} (hb : 0 < b) (hk : b ≤ N.sqrt) (ha : d ∣ b) :
    bankReadZ N d (buildRows N d left w p ds) s b =
    farData N s (localScale N d) (left b) b w p ds := by
  have h1 := Nat.div_mul_cancel ha
  have h2 : 0 < b/d := Nat.div_pos (Nat.le_of_dvd hb ha) hd
  have h3 : b/d-1 < N.sqrt/d := by have : b/d ≤ N.sqrt/d := Nat.div_le_div_right hk; omega
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  have hg := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hu : 0 < bins N (localScale N d) := by unfold bins; positivity
  have h4 := binRange hs hu
  simp only [bankReadZ,buildRows,Array.getD_eq_getD_getElem?,Array.size_ofFn,
    getElem?_pos, h3,h4,Array.getElem_ofFn,Option.getD_some,Nat.sub_add_cancel h2,h1]
  exact dataShare hn hm (representativeEq hu s) _ _ _ _ _ hdiv
end Rectangles.Analysis.Line
