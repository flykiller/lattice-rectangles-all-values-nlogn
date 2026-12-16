import DigitCoefficients
import WideScatter

noncomputable section
namespace Rectangles.Analysis.Spread.TwoPass
open Line Line.Fixed Line.ZTransform Finset Safe
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable {N j : ℕ} {s : Source} {k : ℤ}

def guard (N : ℕ) := 12*wideWidth N+5*precision N+26
def bitsIn (N : ℕ) := MainFFT.bits N + guard N
def loss (N : ℕ) := 12*wideWidth N+3*precision N+16
def packet (N : ℕ) (w : Bool) (s : Source) : Packet :=
  ⟨↑(size N * Poles.val s.2),s.1,(Digits.shift N w s.1 (Poles.val s.2)).eval (bitsIn N)⟩

def column (N : ℕ) (w : Bool) :=
  finish (MainFFT.len N) (bitsIn N) (guard N) (raw N (bitsIn N) (packet N w))

theorem runEq (N : ℕ) (w : Bool) :
    runColumn N ((Digits.sources N).map (packet N w)) = column N w := by
  unfold runColumn
  rw [widthEq]
  rfl

theorem inputWidth (hn : 2 ≤ N) : bitsIn N ≤ 32*precision N+458 := by
  have := (MainFFT.widthBound N).2.1
  have := (widthBounds hn).2
  unfold bitsIn guard wideWidth
  omega

theorem packetPosition (hs : s ∈ Spread.sources N) (w : Bool) :
    let u := packet N w s
    0 < u.d ∧ (∀ k, bucket (MainFFT.len N) u k = indexAt N s.2 k) ∧
    ((↑(u.a%u.d):ℝ)/u.d) = frac N s.2 := by
  intro u
  have hd : 0 < s.1 := (mem_Ico.mp (mem_sigma.mp hs).1).1
  have hd' : 0 < u.d := Int.natCast_pos.mpr hd
  have ha : position N s.2 = (u.a:ℝ)/u.d := by
    simp [position,u,packet]
  refine ⟨hd',fun k => ?_,?_⟩
  · rw [bucket,MainFFT.sizeEq,indexAt,wrap,baseIndex,ha,floorRatio _ _ hd']
  · rw [frac,ha]
    change (↑(u.a%(s.1:ℤ)):ℝ)/(↑(s.1:ℤ):ℝ) = Int.fract ((u.a:ℝ)/(↑(s.1:ℤ):ℝ))
    rw [Int.cast_natCast,Int.fract_div_intCast_eq_div_intCast_mod]

theorem shiftedBound (hn : 2 ≤ N) (w : Bool) (hs : s ∈ Spread.sources N) :
    ‖unpack (bitsIn N) (packet N w s).z‖ ≤ 2^(3*precision N+13) := by
  have hd : 0 < s.1 := (mem_Ico.mp (mem_sigma.mp hs).1).1
  have hu : ‖shifted N w s‖ ≤ 2^(3*precision N+12) := by
    rw [shifted,norm_mul,Poles.wave,norm_pow,norm_inv,
      (Poles.primitivePhaseOrder hd s.2).norm'_eq_one hd.ne',inv_one,one_pow,mul_one]
    exact (single_le_sum (f:=fun a => ‖coefficient N w a‖) (fun _ _ => norm_nonneg _) hs).trans
      (massCap hn w)
  have he := ((Digits.shiftGood hn hs w).accurate (bitsIn N)).trans (stepSmall _)
  have ht := norm_add_le (unpack (bitsIn N) (packet N w s).z - shifted N w s) (shifted N w s)
  rw [sub_add_cancel] at ht
  have h1 : (1:ℝ) ≤ 2^(3*precision N+12) := one_le_pow₀ (by norm_num)
  rw [show 3*precision N+13 = (3*precision N+12)+1 by omega,pow_succ]
  exact ht.trans ((add_le_add he hu).trans (by linarith))

theorem termError (hn : 2 ≤ N) (w : Bool) (hs : s ∈ Spread.sources N)
    (hk : k ∈ nodes (wideWidth N)) (j : ℕ) :
    let H := bitsIn N
    ‖unpack (H+(H+H)) (termAt (MainFFT.len N) H (wideWidth N) (packet N w s) k j) -
      (if indexAt N s.2 k = j then shifted N w s * (wideLag N s k:ℂ) else 0)‖ ≤
      2^(loss N)*stepSize H := by
  intro H
  let t := wideWidth N
  let u := packet N w s
  obtain ⟨hd,ha,hx⟩ := packetPosition hs w
  rw [termAt,ha]
  split
  · let z := atIndex H t (buildPair H t (u.a%u.d) u.d) k
    let l := value (H+H) z
    let v := unpack H u.z
    let e := stepSize H
    have ep : 0 ≤ e := by unfold e stepSize; positivity
    have he : |l - wideLag N s k| ≤ 2^(12*t+2)*e := by
      rw [wideLag,← hx]
      exact pairError hk H hd (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd).le
    have hw : |wideLag N s k| ≤ 2^(12*t+2) :=
      (lagCap N s hk).trans (pow_le_pow_right₀ (by norm_num) (by unfold t; omega))
    have hz : unpack (H+H) (z,0) = (l:ℂ) := by
      apply Complex.ext <;> simp only [unpack,l,value,Complex.ofReal_re,Complex.ofReal_im,Int.cast_zero,zero_div]
    rw [timesEq,hz]
    let q := wideLag N s k
    change ‖v*(l:ℂ) - shifted N w s*(q:ℂ)‖ ≤ _
    rw [show v*(l:ℂ) - shifted N w s*(q:ℂ) =
        v*((l-q:ℝ):ℂ) + (v-shifted N w s)*(q:ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hv : ‖v - shifted N w s‖ ≤ e := (Digits.shiftGood hn hs w).accurate H
    have ht : ‖v‖ ≤ 2^(3*precision N+13) := shiftedBound hn w hs
    refine (add_le_add (mul_le_mul ht he (abs_nonneg _) (by positivity))
      (mul_le_mul hv hw (abs_nonneg _) ep)).trans ?_
    have h1 : (1:ℝ) ≤ 2^(3*precision N+13) := one_le_pow₀ (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (2:ℝ)^(12*t+2)*e by positivity)
    have hl : loss N = (3*precision N+13)+(12*t+2)+1 := by unfold loss t; omega
    rw [hl,pow_succ (2:ℝ) ((3*precision N+13)+(12*t+2)),pow_add (2:ℝ) (3*precision N+13)]
    change _ ≤ _ * e
    linarith only [h2]
  · rw [unpackZero,sub_self,norm_zero]; unfold stepSize; positivity

theorem rawError (hn : 2 ≤ N) (w : Bool) (hj : j < MainFFT.len N) :
    let H := bitsIn N
    ‖unpack (H+(H+H)) (load (raw N H (packet N w)).data j) -
      wideUniformArray N w j‖ ≤ stepSize (MainFFT.bits N) := by
  intro H
  have hs : ((Spread.sources N).card:ℝ) ≤ 2^(precision N+4) := by
    rw [pow_add]
    exact_mod_cast (show (Spread.sources N).card ≤ 2^precision N*2^4 by
      have := sourcesBound N; have := precisionBound N; omega)
  have hk : ((nodes (wideWidth N)).card:ℝ) ≤ 2^(precision N+6) := by
    rw [nodeCount,pow_add]
    have hp : precision N < 2^precision N := Nat.lt_two_pow_self
    have hw := (widthBounds hn).2
    exact_mod_cast (show 2*wideWidth N ≤ 2^precision N*2^6 by unfold wideWidth; omega)
  rw [(scatterSpec N H (packet N w)).2.2 j hj,unpackSum,wideUniformArray,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ Spread.sources N, ∑ _k ∈ nodes (wideWidth N), (2:ℝ)^loss N * stepSize H := by
      apply sum_le_sum
      intro s hs'
      rw [unpackSum,← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun k hk' => termError hn w hs' hk' j))
    _ ≤ 2^(precision N+4)*(2^(precision N+6)*(2^loss N * stepSize H)) := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      unfold stepSize
      gcongr
    _ = _ := by
      have hg : guard N = (precision N+4)+((precision N+6)+loss N) := by unfold guard loss; omega
      unfold H bitsIn stepSize
      rw [← mul_assoc (2^(precision N+6):ℝ),← pow_add,← mul_assoc,← pow_add,← hg,
        pow_add (2:ℝ) (MainFFT.bits N)]
      field_simp

theorem columnSpec (hn : 2 ≤ N) (w : Bool) :
    (column N w).data.size = MainFFT.len N ∧
    (column N w).ticks = 2*MainFFT.len N+(Spread.sources N).card*(6*wideWidth N) ∧
    MainFFT.close N w (column N w).data := by
  obtain ⟨_,hc,_⟩ := scatterSpec N (bitsIn N) (packet N w)
  refine ⟨Array.size_ofFn,?_,?_⟩
  · simp only [column,finish,hc]; omega
  · intro j hj
    simp only [column,finish,loadFn _ hj,shrinkEq (MainFFT.bits N)]
    rw [← Nat.add_assoc (MainFFT.bits N) (guard N) (bitsIn N + bitsIn N)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (encodeBound _ _) (rawError hn w hj)).trans_eq (two_mul _).symm)

end Rectangles.Analysis.Spread.TwoPass
