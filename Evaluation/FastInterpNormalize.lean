import FastInterpWidth
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Level Transfer Finset
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}

theorem absCap {z : ℤ} (hz : Scalar e z) : Cap z.natAbs e := by
  unfold Cap
  rw [Scalar,CyclicRow.Width.Small,← Int.natCast_natAbs] at hz
  exact_mod_cast hz

theorem divSmall {z : ℤ} (hz : Scalar e z) (v : ℤ) : Scalar e (z/v) := by
  rw [Scalar,CyclicRow.Width.Small,← Int.natCast_natAbs]
  exact_mod_cast (Int.natAbs_ediv_le_natAbs z v).trans (absCap hz)

variable {x : Fraction}
theorem level (hx : Fr L x) : Series.levelIndex x ≤ L := by
  let m := max x.den (max |x.re| |x.im|)
  have hm : Scalar L m := by
    have hp : 0 ≤ m := hx.pos.le.trans (le_max_left _ _)
    rw [Scalar,CyclicRow.Width.Small,abs_of_nonneg hp]
    exact max_le ((le_abs_self _).trans hx.den) (max_le hx.re hx.im)
  have he : (m/x.den).toNat ≤ 2^L := (show (m/x.den).toNat ≤ (m/x.den).natAbs by omega).trans (absCap (divSmall hm x.den))
  exact (Nat.log_mono_right he).trans_eq (Nat.log_pow (by decide : 1 < 2) L)

def Rounded (N L : ℕ) (u D : ℤ) :=
  let z := u*128*Short.radius N
  Scalar (3*L) z ∧ Scalar (4*L) (2*z+D) ∧ Scalar (3*L) (2*D) ∧
  Scalar (4*L) (nearest z D) ∧ Scalar (6*L) (nearest z D*D) ∧ Scalar (7*L) (Interp.off N u D)
theorem offset {z D : ℤ} (hp : precision N ≤ L) (hl : 32 ≤ L) (hz : Scalar L z)
    (hd : Scalar (2*L) D) : Rounded N L z D := by
  let m := z*128*Short.radius N
  have ht : Scalar 1 2 := by unfold Scalar CyclicRow.Width.Small; decide
  have hm : Scalar (3*L) m :=
    ((hz.prod (show Scalar 7 128 by unfold Scalar CyclicRow.Width.Small; decide)).prod (smallNat (CyclicRow.Width.radiusCap N))).up (by omega)
  have hn : Scalar (4*L) (2*m+D) := ((ht.prod hm).sum (hd.up (by omega))).up (by omega)
  have hq : Scalar (4*L) (nearest m D) := divSmall hn _
  have hv : Scalar (6*L) (nearest m D*D) := (hq.prod hd).up (by omega)
  exact ⟨hm,hn,(ht.prod hd).up (by omega),hq,hv,((hm.up (by omega)).diff hv).up (by omega)⟩

def Normal (N L : ℕ) (x : Fraction) :=
  let D := x.den*2^Series.levelIndex x
  Series.levelIndex x ≤ L ∧ Rounded N L x.re D ∧ Rounded N L x.im D ∧
  Fr (7*L) (Interp.normalized N x)

theorem normalize (hp : precision N ≤ L) (hl : 32 ≤ L) (hx : Fr L x) : Normal N L x := by
  have ha := level hx
  have hd : Scalar (2*L) (x.den*2^Series.levelIndex x) :=
    (hx.den.prod (powSmall _)).up (by omega)
  have hr := offset hp hl hx.re hd
  have hi := offset hp hl hx.im hd
  exact ⟨ha,hr,hi,hr.2.2.2.2.2,hi.2.2.2.2.2,hd.up (by omega),mul_pos hx.pos (by positivity)⟩
