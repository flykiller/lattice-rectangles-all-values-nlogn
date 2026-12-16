import FastJobCore

namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Level Finset
variable {N s m l : ℕ} {x y : ℤ}

theorem gridCap (hs : s < grid N) :
    (s:ℤ).natAbs ≤ angleCap N ∧ (denominator N:ℤ).natAbs ≤ angleCap N := by
  simp only [Int.natAbs_natCast,angleCap]; omega

theorem cellCap (hs : s < grid N) (hm : m ≤ 2*N.sqrt) :
    (Strip.slopeNum N s m).natAbs ≤ angleCap N ∧ (Strip.scale N m).natAbs ≤ angleCap N := by
  have hc : (Strip.cellCount N m).natAbs ≤ 16*N.sqrt*(2*N.sqrt) := by
    simp only [Strip.cellCount,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ hm
  have hx := Nat.mul_le_mul hs.le hc
  unfold Strip.slopeNum Strip.scale angleCap
  have ht := Int.natAbs_ediv_le_natAbs ((s:ℤ)*Strip.cellCount N m) (Short.modulus N)
  have he := Int.natAbs_add_le (2*((s:ℤ)*Strip.cellCount N m/Short.modulus N)) 1
  simp only [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 from rfl,
    show (1:ℤ).natAbs = 1 from rfl] at he ht ⊢
  rw [Nat.mul_assoc 2, Nat.add_mul (grid N),one_mul]
  omega


def inRange (N : ℕ) : Level.Job → Prop
  | .empty => True
  | .one j => j ≤ N.sqrt
  | .row z => GoodRow N z

theorem captureRange {S : Finset ℕ} {t : Tips} (hc : captures S l t)
    (hp : ∀ i ∈ S, i ≤ N.sqrt) (hx : x.natAbs ≤ angleCap N) (hy : y.natAbs ≤ angleCap N) :
    inRange N (job x y (translate l t)) := by
  have htag (i : ℕ) (hi : i ≤ N.sqrt) : (nearest (x*i) y).natAbs ≤ tagCap N := by
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
    simp only [Int.natAbs_mul,Int.natAbs_natCast,tagCap]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx hi)) hy
  cases t with
  | empty => trivial
  | one u =>
    change S = {l+u} at hc
    exact hp _ (by rw [hc]; exact mem_singleton_self _ : l+u ∈ S)
  | many a b c =>
    change Extremes S (l+a) (l+b) (l+c) at hc
    have ha := hp _ hc.lo
    have hb := hp _ hc.next
    have hd := hp _ hc.hi
    exact ⟨ha,(Nat.sub_le _ _).trans hb,(Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans hd),
      htag _ ha,(Int.natAbs_sub_le _ _).trans (Nat.add_le_add (htag _ hb) (htag _ ha))⟩

theorem zeroRange {S : Finset ℕ} {t : Tips} (hc : captures S 0 t)
    (hp : ∀ i ∈ S, i ≤ N.sqrt) (hx : x.natAbs ≤ angleCap N) (hy : y.natAbs ≤ angleCap N) :
    inRange N (job x y t) := by
  have he : translate 0 t = t := by cases t <;> simp [translate]
  simpa only [he] using captureRange hc hp hx hy

end Rectangles.Analysis.Digits.Fast.Online
