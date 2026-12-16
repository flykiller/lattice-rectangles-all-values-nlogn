import SparseCost
import ActiveCost

namespace Rectangles.Analysis.Digits.Sweep
open Line Line.Fixed Finset
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

-- An event is indexed by (frequency, nearest turn).
abbrev Event := ℕ × ℕ
def radius (N : ℕ) := widthNum N * grid N / (32*N.sqrt)
def lower (N : ℕ) (e : Event) := e.2*grid N - min (radius N) (grid N/2)
def firstAt (N : ℕ) (e : Event) := (lower N e + e.1 - 1) / e.1
def lastAt (N : ℕ) (e : Event) :=
  (e.2*grid N + min (radius N) ((grid N-1)/2)) / e.1

def events (N : ℕ) : List Event :=
  (List.range' 1 (2*N.sqrt-1)) ×ˢ List.range (2*N.sqrt)

def turn (N s j : ℕ) := (2*(s*j)+grid N)/(2*grid N)

variable {N s j q : ℕ}

theorem memEvents : (j,q) ∈ events N ↔ 1 ≤ j ∧ j < 2*N.sqrt ∧ q < 2*N.sqrt := by
  rw [events,List.mem_product,List.mem_range',List.mem_range]
  constructor
  · rintro ⟨⟨i,hi,he⟩,hq⟩
    omega
  · rintro ⟨hj,hl,hq⟩
    exact ⟨⟨j-1,by omega,by omega⟩,hq⟩

theorem eventsUnique (N : ℕ) : (events N).Nodup :=
  (List.nodup_range' 1 (by decide)).product List.nodup_range

theorem eventCount (N : ℕ) : (events N).length ≤ 4*N := by
  rw [events,List.length_product,List.length_range',List.length_range]
  calc
    _ ≤ 2*N.sqrt*(2*N.sqrt) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 4*(N.sqrt*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem turnBound (hs : s < grid N) : turn N s j ≤ j := by
  have hd : 0 < grid N := by omega
  apply Nat.le_of_lt_succ
  rw [turn,Nat.div_lt_iff_lt_mul (by positivity)]
  have he := Nat.mul_le_mul_right j hs.le
  nlinarith only [he,hd]

theorem turnSpec :
    turn N s j = q ↔ q*grid N ≤ s*j + grid N/2 ∧ s*j ≤ q*grid N + (grid N-1)/2 := by
  have hd := (Safe.gridAll N).1
  rw [le_antisymm_iff,turn,Nat.le_div_iff_mul_le (by positivity),← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul (by positivity)]
  rw [show (q+1)*(2*grid N) = 2*(q*grid N)+2*grid N by ring,
      show q*(2*grid N) = 2*(q*grid N) by ring]
  omega

theorem chosenTurn (hn : 2 ≤ N) (ht : turn N s j = q) :
    chosen N s j = true ↔ q*grid N ≤ s*j + radius N ∧ s*j ≤ q*grid N + radius N := by
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : nearest (↑s * ↑j) (↑(grid N)) = (q:ℤ) := by
    rw [← ht,turn,nearest]
    push_cast
    rfl
  rw [chosen,decide_eq_true_eq]
  rw [he,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,
    show (32:ℤ)*N.sqrt = ↑(32*N.sqrt) by push_cast; rfl]
  let a := (↑(s*j):ℤ) - ↑(q*grid N)
  have ha : |a| = (a.natAbs:ℤ) := (Int.natCast_natAbs a).symm
  change |a| * ↑(32*N.sqrt) ≤ (↑(widthNum N * grid N):ℤ) ↔ _
  rw [ha,← Nat.cast_mul,Int.ofNat_le,radius,← Nat.le_div_iff_mul_le (by positivity)]
  unfold a
  omega

theorem inArc (hn : 2 ≤ N) (hj : 0 < j) :
    firstAt N (j,q) ≤ s ∧ s ≤ lastAt N (j,q) ↔
      turn N s j = q ∧ chosen N s j = true := by
  have hl : firstAt N (j,q) ≤ s ↔ lower N (j,q) ≤ s*j := by
    rw [firstAt,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hj,Nat.succ_mul]
    dsimp only
    omega
  rw [hl,lower,lastAt,Nat.le_div_iff_mul_le hj]
  dsimp only
  by_cases ht : turn N s j = q
  · rw [chosenTurn hn ht]
    have := turnSpec.mp ht
    omega
  · have := mt turnSpec.mpr ht
    omega

end Rectangles.Analysis.Digits.Sweep
