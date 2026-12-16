import FastTensorWidth
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue Machine
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {s : Shape} {N d e n A B H M L : ℕ}

def peak (n A H : ℕ) :=
  let m := level n
  let G := firstBits m A 0 (finalBits m A H)
  G + Blue.margin m A + extra (A+1+1)

theorem peakBound (hn : 0 < n) (hx : Cap n L) (ha : Cap A (16*L+10)) (H : ℕ) :
    peak n A H ≤ H+120*L+240 := by
  let m := level n
  have hm : Cap (2^m) (2+L) := Nat.le_trans (lengthBound hn).2 (capFour.times hx)
  have h4 : Cap (4^m) ((2+L)+(2+L)) := by
    rw [show 4=2*2 by rfl,mul_pow]
    exact hm.times hm
  have hy : Cap (2^m*(0+1)) (2+L) := by simpa using hm
  have hx' := hm.times (ha.plus capOne)
  have hu : Cap (scaleBound m A 0) (18*L+15) := (hx'.times hy).enlarge (by omega)
  have hc : Cap (2^m*(scaleBound m A 0+1)) (19*L+18) :=
    (hm.times (hu.plus capOne)).enlarge (by omega)
  have h1 := ((capOne.plus (hc.times capOne)).plus capOne).extraBound
  have h2 := ((hc.plus capOne).plus capOne).extraBound
  have h3 := (h4.times (hu.plus capTwo)).extraBound
  have h5 := ((hx'.plus hy).plus capOne).extraBound
  have h6 := (h4.times (ha.plus capTwo)).extraBound
  have h7 := ((ha.plus capOne).plus capOne).extraBound
  simp only [peak,firstBits,finalBits,Blue.margin]
  unfold m at *
  omega

def fits (H M : ℕ) : Shape → ℕ → Prop
  | .one,_ => True
  | .axis n,A => peak n A H ≤ M
  | .both a b,A => fits H M b A ∧ fits H M a (grow b A)

theorem leGrow (hs : 0 < s.size) (A : ℕ) : A ≤ grow s A :=
  (Nat.le_mul_of_pos_left A hs).trans (Nat.le_add_right _ _)

theorem fitsBound (hs : 0 < s.size) (hx : Cap s.size L)
    (ha : Cap (grow s A) (16*L+10)) (H : ℕ) :
    fits H (H+120*L+240) s A := by
  induction s generalizing A with
  | one => trivial
  | axis n => exact peakBound hs hx (Nat.le_trans (leGrow hs A) ha) H
  | both a b ia ib =>
    rw [Shape.size] at hs hx
    have hu : 0 < a.size := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hs; omega)
    have hv : 0 < b.size := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hs; omega)
    rw [growBoth] at ha
    exact ⟨ib hv (Nat.le_trans (Nat.le_mul_of_pos_left _ hu) hx)
        (Nat.le_trans (leGrow hu _) ha),
      ia hu (Nat.le_trans (Nat.le_mul_of_pos_right _ hv) hx) ha⟩

theorem internalWidth (hn : 2 ≤ N) (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (ord w : Bool) (hp : 0 < e) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let A := total (fun i : U e => atKey r (d/e * (i⁻¹ : U e).val.val))
    let B := total (fun i : U e => Machine.kernel (coeffs N ord w) i)
    let s := (Mixed.radix hp).shape
    let H := batchBits N + extra (guard s A B)
    let M := H+120*(precision N+3)+240
    M ≤ 316*precision N+1354 ∧ fits H M s (A+1) ∧ fits H M s (B+1) ∧
      fits H M s (grow s (A+1)*grow s (B+1)+1) := by
  intro r A B s H M
  let L := precision N+3
  obtain ⟨hx,ha,hb⟩ := dataBounds hd he ord w
  have eq : s.size = _ := Mixed.sizeEq hp (Mixed.radix hp)
  have hs : 0 < s.size := by rw [eq]; exact Nat.totient_pos.mpr hp
  have hl : Cap s.size L := by rw [eq]; exact Nat.le_trans (Nat.totient_le _) hx
  have hh : H ≤ 196*precision N+754 := columnWidth hn hd he ord w hp
  have ax : Cap (grow s (A+1)) (7*L+2) :=
    (capGrow hs hl (ha.plus capOne)).enlarge (by unfold L; omega)
  have bx : Cap (grow s (B+1)) (4*L+2) :=
    (capGrow hs hl (hb.plus capOne)).enlarge (by unfold L; omega)
  have cx := capGrow hs hl ((ax.times bx).plus capOne)
  exact ⟨by unfold M; omega, fitsBound hs hl (ax.enlarge (by omega)) H,
    fitsBound hs hl (bx.enlarge (by omega)) H, fitsBound hs hl (cx.enlarge (by omega)) H⟩

end Rectangles.Analysis.Digits.Fast.Tensor
