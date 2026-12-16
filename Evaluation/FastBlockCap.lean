import FastBank
import FastTensorInternal
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue Tensor
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {N d e n L A B : ℕ}

theorem sizeCap (N : ℕ) : 8*N.sqrt ≤ 2^(precision N+3) := by
  have hh : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have := Nat.sqrt_le_self N
  rw [pow_add]
  omega

theorem axisCap {f : ℕ → Code} (h : ∀ i, Cap (f i).bound A) (hn : Cap n L) :
    Cap (cap n f) (L+A) := by
  have hh := sumCap (List.range n) (fun i => (f i).bound) (2^A) (fun i _ => h i)
  rw [List.length_range] at hh
  exact Nat.le_trans hh (hn.times (show Cap (2^A) A from le_rfl))

theorem bothCap {f : U e → Code} (h : ∀ i, Cap (f i).bound A)
    (t : Layout e) (hn : Cap t.n L) :
    Cap (both t.n (along t f)) (L+A) :=
  max_le (axisCap (fun i => h (point t (false,i))) hn)
    (axisCap (fun i => h (point t (true,i))) hn)

theorem blockCap (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ divisors d)
    (ord w : Bool) (H : ℕ) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let c := coeffs N ord w
    Cap (((prepare e).run r c d H).bound) (10*(precision N+3)+2) := by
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
  unfold prepare
  cases method e with
  | tensor =>
    rw [dite_eq_left hpos]
    exact (hx.times (ha.times hc)).enlarge (by omega)
  | cycle t h =>
    have hn : Cap t.n L :=
      Nat.le_trans (show t.n = e.totient from Mixed.sizeEq hpos (Mixed.oneAxis t h)).le
        (Nat.le_trans (Nat.totient_le _) hx)
    have h1 := axisCap (fun i => hw (t.a^i)) hn
    have h2 := axisCap (fun i => hg (t.a^i)) hn
    exact (hn.times ((h1.plus capOne).times (h2.plus capOne))).enlarge (by unfold L; omega)
  | pair t h =>
    let : NeZero e := ⟨hpos.ne'⟩
    have hlen : Cap (unitList e).length L := by
      rw [← List.toFinset_card_of_nodup (unitNodup _),unitsEq hpos,units,dite_eq_left hpos,card_univ,
        ZMod.card_units_eq_totient]
      exact Nat.le_trans (Nat.totient_le _) hx
    have ht : 2*t.n = e.totient := Mixed.sizeEq hpos (Mixed.twoAxes t h)
    have hn : Cap t.n L := Nat.le_trans (by omega : t.n ≤ e.totient)
      (Nat.le_trans (Nat.totient_le _) hx)
    have h1 := bothCap hw t hn
    have h2 := bothCap hg t hn
    exact (hlen.times ((h1.plus capOne).times (h2.plus capOne))).enlarge (by unfold L; omega)

end Rectangles.Analysis.Digits.Fast.Machine
