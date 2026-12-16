import FastFreeze
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue Tensor
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {N d e n L A B : ℕ}

-- stage evaluates the original signal at G + margin, once for each input.
def cycleNeed (n A B b : ℕ) :=
  let m := level n
  firstBits m A B (postBits m A B b) + max (Blue.margin m A) (Blue.margin m B)

theorem cycleReserve (hn : 0 < n) (hx : Cap n (precision N+3))
    (ha : Cap A (precision N+3+5*(precision N+3))) (hb : Cap B (precision N+3+2*(precision N+3)))
    {b : ℕ} (h : b ≤ batchBits N+3) : cycleNeed n A B b + 2 ≤ magnitude N := by
  let L := precision N+3
  let m := level n
  have hm : Cap (2^m) (2+L) := Nat.le_trans (lengthBound hn).2 (capFour.times hx)
  have h4 : Cap (4^m) ((2+L)+(2+L)) := by
    rw [show 4=2*2 by rfl,mul_pow]
    exact hm.times hm
  have hu := hm.times (ha.plus capOne)
  have hv := hm.times (hb.plus capOne)
  have ht : Cap (scaleBound m A B) (11*L+6) := (hu.times hv).enlarge (by unfold L; omega)
  have h1 := (((hm.times (ht.plus capOne)).plus capOne).plus capOne).extraBound
  have h2 := (h4.times (ht.plus capTwo)).extraBound
  have h3 := ((hu.plus hv).plus capOne).extraBound
  have h4a := (h4.times (ha.plus capTwo)).extraBound
  have h4b := (h4.times (hb.plus capTwo)).extraBound
  simp only [cycleNeed,firstBits,postBits,Blue.margin,magnitude]
  unfold batchBits at h
  unfold m L at *
  omega

def inputNeed (e d H : ℕ) (r : Row) (c : Array (Array Code)) :=
  let a := fun i => atKey r (d/e * (i⁻¹ : U e).val.val)
  let g := fun i : U e => Machine.kernel c i
  match method e with
  | .tensor => if he : 0 < e then
        H + extra (Tensor.guard (Mixed.radix he).shape (Tensor.total a) (Tensor.total g)) else 0
  | .cycle t _ =>
      cycleNeed t.n (cap t.n (weightAxis t.a d r)) (cap t.n (kernelAxis t.a c)) H
  | .pair t _ =>
      cycleNeed t.n (both t.n (along t a)) (both t.n (along t g)) (H+3)

theorem inputReserve (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (ord w : Bool) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let c := coeffs N ord w
    inputNeed e d (batchBits N) r c + 2 ≤ magnitude N := by
  intro r c
  let L := precision N+3
  let a := fun i : U e => atKey r (d/e * (i⁻¹ : U e).val.val)
  let g := fun i : U e => Machine.kernel c i
  have hp := (mem_filter.mp he).2
  have hpos : 0 < e := by omega
  have hb : e < 4*N.sqrt :=
    lt_of_le_of_lt (Nat.le_of_dvd (mem_Ico.mp hd).1 (Nat.mem_divisors.mp (mem_filter.mp he).1).1)
      (mem_Ico.mp hd).2
  have hr : 8*N.sqrt ≤ 2^L := sizeCap N
  obtain ⟨hx,ha,hc⟩ := dataBounds hd he ord w
  have hw (i : U e) : Cap (a i).bound (5*L) := by
    unfold Cap
    rw [mul_comm, pow_mul]
    exact rowCap (by omega : 4*N.sqrt ≤ 2^L) (by omega) hd ord w _
        (mem_Ico.mp (liftFacts he i⁻¹).1).2
  have hg (i : U e) : Cap (g i).bound (2*L) := by
    unfold Cap
    rw [mul_comm, pow_mul]
    exact kernelCap hp hb hr ord w i
  unfold inputNeed
  dsimp only
  cases method e with
  | tensor =>
    rw [dite_eq_left hpos]
    have eq := Mixed.sizeEq hpos (Mixed.radix hpos)
    have hs : 0 < (Mixed.radix hpos).shape.size := by rw [eq]; exact Nat.totient_pos.mpr hpos
    have hl : Cap (Mixed.radix hpos).shape.size L := by
      rw [eq]; exact Nat.le_trans (Nat.totient_le _) hx
    have hh := guardWidth hs hl (A:=Tensor.total a) (B:=Tensor.total g) ha hc
    exact (Nat.add_le_add_right (Nat.add_le_add_left hh (batchBits N)) 2).trans
      (by unfold batchBits magnitude L; omega)
  | cycle t h =>
    have hn : Cap t.n L :=
      Nat.le_trans (show t.n = e.totient from Mixed.sizeEq hpos (Mixed.oneAxis t h)).le
        (Nat.le_trans (Nat.totient_le _) hx)
    have h1 := axisCap (fun i => hw (t.a^i)) hn
    have h2 := axisCap (fun i => hg (t.a^i)) hn
    exact cycleReserve h.cycle.pos hn h1 h2 (by omega)
  | pair t h =>
    have ht : 2*t.n = e.totient := Mixed.sizeEq hpos (Mixed.twoAxes t h)
    have hn : Cap t.n L := Nat.le_trans (by omega : t.n ≤ e.totient)
      (Nat.le_trans (Nat.totient_le _) hx)
    have h1 := bothCap hw t hn
    have h2 := bothCap hg t hn
    have hp' := (h.right 1).1
    exact cycleReserve (by omega : 0 < t.n) hn h1 h2 le_rfl

theorem inputRead (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (ord w : Bool) (x : Code) (b : ℕ)
    (hb : b ≤ inputNeed e d (batchBits N) ((shelf (Memo.build N) N ord w).getD d empty)
      (coeffs N ord w) ∨ b ≤ readBits N+3) :
    (Cached.save (magnitude N) x).eval b =
      shrink (2^(magnitude N-b)) (x.eval (magnitude N)) := by
  have hh : b+2 ≤ magnitude N := by
    rcases hb with h|h
    · exact (Nat.add_le_add_right h _).trans (inputReserve hd he ord w)
    · unfold readBits at h
      unfold magnitude
      omega
  simp only [Cached.save,Cached.stored,ite_eq_left hh]

end Rectangles.Analysis.Digits.Fast.Machine
