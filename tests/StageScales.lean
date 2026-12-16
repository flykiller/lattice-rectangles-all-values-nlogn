import FastPanelCount
import FastPrepAtlasLinear
import FastPrepLeafVolume
import FastPrepCubeVolume

/- Fractional powers in Table 1, expressed using inequalities on natural
   numbers. The constants are fixed before N. The objects in these bounds
   are the rounded layout and the actual dimensions used by the program. -/
namespace Rectangles.Analysis.StageScales
open Digits.Fast
open Digits.Fast.CyclicRow.Ram.Flow.Cells.Setup.SeriesWork
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N i a b k c e : ℕ}

/-- The length x has order N^(a/b). -/
def Size (x : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, 2^32 ≤ N →
    N^a ≤ C * (x N)^b ∧ (x N)^b ≤ C * N^a

/-- The record count x is O(P^k N^(a/b)), after raising to the power b. -/
def Count (x : ℕ → ℕ) (k a b : ℕ) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, 2^32 ≤ N →
    (x N)^b ≤ C * ((precision N)^(k*b) * N^a)

private theorem bits (N : ℕ) : 1 ≤ precision N :=
  Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ N+2)

private theorem sqrtPair (hn : 2^32 ≤ N) :
    N.sqrt^2 ≤ N ∧ N ≤ 4*N.sqrt^2 := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have he : N.sqrt.succ ≤ 2*N.sqrt := by omega
  exact ⟨Nat.sqrt_le' _,(Nat.lt_succ_sqrt N).le.trans
    ((Nat.mul_le_mul he he).trans_eq (by ring))⟩

private def width (i N : ℕ) := 2^(i*Nat.clog 2 N.sqrt/5)

private theorem widthPair (hn : 2^32 ≤ N) (hi : i ≤ 4) :
    N.sqrt^i ≤ 16*(width i N)^5 ∧ (width i N)^5 ≤ 16*N.sqrt^i := by
  let q := Nat.clog 2 N.sqrt
  have hs : 1 < N.sqrt := by
    have := (sqrtPair hn).2
    by_contra! h
    have : N.sqrt^2 ≤ 1^2 := Nat.pow_le_pow_left h _
    omega
  have hq : 0 < q := Nat.clog_pos (by decide : 1 < 2) hs
  have hl : N.sqrt ≤ 2^q := Nat.le_pow_clog (by decide : 1 < 2) _
  have hu : 2^q ≤ 2*N.sqrt := by
    have : 2^q.pred < N.sqrt := Nat.pow_pred_clog_lt_self 2 hs
    rw [← Nat.succ_pred_eq_of_pos hq,pow_succ]
    omega
  change N.sqrt^i ≤ 16*(2^(i*q/5))^5 ∧ (2^(i*q/5))^5 ≤ 16*N.sqrt^i
  constructor
  · apply (Nat.pow_le_pow_left hl i).trans
    rw [← pow_mul,← pow_mul,show (16:ℕ) = 2^4 by decide,← pow_add,Nat.mul_comm q i]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ (2^q)^i := by
        rw [← pow_mul,← pow_mul,Nat.mul_comm q i]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (2*N.sqrt)^i := Nat.pow_le_pow_left hu _
      _ ≤ 16*N.sqrt^i := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi)

private theorem widthSize (hi : i ≤ 4) (h : i*b = 2*a) :
    Size (width i) a (5*b) := by
  refine ⟨4^a*16^b,fun N hn => ?_⟩
  obtain ⟨hs,ht⟩ := sqrtPair hn
  obtain ⟨hl,hu⟩ := widthPair hn hi
  rw [pow_mul]
  constructor
  · calc
      _ ≤ (4*N.sqrt^2)^a := Nat.pow_le_pow_left ht _
      _ = 4^a*(N.sqrt^i)^b := by rw [mul_pow,← pow_mul,← pow_mul,h]
      _ ≤ 4^a*(16*(width i N)^5)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
      _ = _ := by rw [mul_pow,Nat.mul_assoc]
  · calc
      _ ≤ (16*N.sqrt^i)^b := Nat.pow_le_pow_left hu _
      _ = 16^b*(N.sqrt^2)^a := by rw [mul_pow,← pow_mul,← pow_mul,h]
      _ ≤ 16^b*N^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))

private theorem radiusSize : Size Line.rad 1 10 := by
  refine ⟨2048,fun N hn => ?_⟩
  rw [pow_one]
  refine ⟨?_,Line.tenthBound (by omega)⟩
  have hp : N ≤ 2^precision N :=
    (Nat.le_add_right N 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  apply hp.trans
  rw [Line.rad,← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    precision N ≤ (precision N+9)/10*10)).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem fineSize : Size Line.fineZ 1 60 := by
  refine ⟨2^59,fun N hn => ?_⟩
  have hp : N ≤ 2^precision N :=
    (Nat.le_add_right N 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hu := Pages.Atlas.precisionCost (N := N) (by omega)
  rw [pow_one,Line.fineZ,← pow_mul]
  constructor
  · rw [← pow_add]
    exact hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : precision N/60*60 ≤ precision N)).trans
        (hu.trans (Nat.mul_le_mul_right _ (by decide)))

private theorem countOf {x y : ℕ → ℕ}
    (scale : ∀ N : ℕ, 2^32 ≤ N → x N ≤ c * (precision N ^ k * y N))
    (power : ∀ N : ℕ, 2^32 ≤ N → (y N)^b ≤ e * N^a) :
    Count x k a b := by
  refine ⟨c^b*e,fun N hn => ?_⟩
  apply (Nat.pow_le_pow_left (scale N hn) b).trans
  rw [mul_pow,mul_pow,← pow_mul]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (power N hn))).trans_eq (by ring)

private theorem meshSide (t N : ℕ) :
    Panel.sites N t ≤ Panel.siteBase * (precision N^2 * (2^t)^2) := by
  have hp := bits N
  have h : Panel.share N ≤ precision N := by unfold Panel.share; omega
  refine (Panel.dimension N t).trans ?_
  rw [← mul_assoc]
  gcongr

private theorem meshBase (hn : 2^32 ≤ N) : 2^(10*Panel.share N) ≤ 2048*N :=
  (Panel.above N).trans (by omega)

private theorem mesh (t : ℕ → ℕ) (u : ℕ)
    (ht : ∀ N, t N = u*Panel.share N) :
    Count (fun N => Panel.sites N (t N)) 2 u 5 := by
  refine countOf (y := fun N => (2^(t N))^2) (c := Panel.siteBase)
    (e := 2048^u) (fun N _ => meshSide (t N) N) (fun N hn => ?_)
  calc
    _ = (2^(10*Panel.share N))^u := by
      rw [ht,← pow_mul,← pow_mul,← pow_mul]
      congr 1
      ring
    _ ≤ (2048*N)^u := Nat.pow_le_pow_left (meshBase hn) _
    _ = _ := mul_pow _ _ _

private theorem meshWork :
    Count (fun N => Panel.sites N (Panel.coarse N) * N.sqrt) 2 7 10 := by
  refine countOf (y := fun N => (2^(Panel.coarse N))^2*N.sqrt)
    (c := Panel.siteBase) (e := 2048^2) ?_ ?_
  · intro N _
    exact (Nat.mul_le_mul_right N.sqrt (meshSide (Panel.coarse N) N)).trans_eq (by ring)
  · intro N hn
    calc
      _ = (2^(10*Panel.share N))^2 * (N.sqrt^2)^5 := by
        rw [mul_pow,Panel.coarse,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
        rw [show Panel.share N*(2*10) = 10*Panel.share N*2 by ring]
      _ ≤ (2048*N)^2 * N^5 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (meshBase hn) _) (Nat.pow_le_pow_left (Nat.sqrt_le' N) _)
      _ = _ := by ring

private theorem boxes : Count Pages.Atlas.volume 4 13 15 := by
  obtain ⟨f,hf⟩ := fineSize
  refine countOf (y := fun N => Line.rad N^8 * Line.fineZ N^4)
    (c := Pages.Atlas.volumeFactor*2^4) (e := 2048^12*f) ?_ ?_
  · intro N _
    have hp := bits N
    apply (Pages.Atlas.volumeBase N).trans
    calc
      _ ≤ Pages.Atlas.volumeFactor * ((2*precision N)^4 * (Line.rad N^8 * Line.fineZ N^4)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring
  · intro N hn
    have hu := (hf N hn).2
    rw [pow_one] at hu
    calc
      _ = (Line.rad N^10)^12 * (Line.fineZ N^60) := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
      _ ≤ (2048*N)^12 * (f*N) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (Line.tenthBound (N := N) (by omega)) _) hu
      _ = _ := by ring

private theorem leaves : Count Leaves.volume 0 1 1 := by
  refine ⟨Leaves.budget*2,fun N hn => ?_⟩
  simp only [pow_one,zero_mul,pow_zero,one_mul]
  exact (Leaves.volumeBound hn).trans
    ((Nat.mul_le_mul_left _ (by omega : N+1 ≤ 2*N)).trans_eq (Nat.mul_assoc _ _ _).symm)

private theorem progressions : Count Cubes.volume 1 7 10 := by
  refine countOf (y := fun N => Line.rad N^2 * N.sqrt)
    (c := 4*515^2) (e := 2048^2) ?_ ?_
  · intro N hn
    have hp := bits N
    have hr : 1 ≤ Line.rad N := Nat.one_le_pow _ _ (by decide)
    have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
    have hh : Cubes.height N ≤ 2*precision N := by unfold Cubes.height; omega
    have ha : Cubes.axis N ≤ 515*Line.rad N := by
      change 514*Line.rad N + 1 ≤ 515*Line.rad N
      omega
    exact (Nat.mul_le_mul hh (Nat.mul_le_mul ha (Nat.mul_le_mul ha
      (by omega : N.sqrt+1 ≤ 2*N.sqrt)))).trans_eq (by ring)
  · intro N hn
    calc
      _ = (Line.rad N^10)^2 * (N.sqrt^2)^5 := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
      _ ≤ (2048*N)^2 * N^5 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (Line.tenthBound (N := N) (by omega)) _)
        (Nat.pow_le_pow_left (Nat.sqrt_le' N) _)
      _ = _ := by ring

/-- All sizes with fractional exponents in Table 1, plus the number
    of summands used to form the coarse coefficients. -/
theorem dimensions :
    Size Line.rad 1 10 ∧ Size Line.fineZ 1 60 ∧
    Size (fun N => (Safe.balanced N).leaf) 1 5 ∧
    Size (fun N => (Safe.balanced N).mid) 3 10 ∧
    Size (fun N => (Safe.balanced N).top) 2 5 ∧
    Count (fun N => Panel.sites N (Panel.coarse N)) 2 1 5 ∧
    Count (fun N => Panel.sites N (Panel.fine N)) 2 2 5 ∧
    Count (fun N => Panel.sites N (Panel.coarse N) * N.sqrt) 2 7 10 ∧
    Count Pages.Atlas.volume 4 13 15 ∧ Count Leaves.volume 0 1 1 ∧
    Count Cubes.volume 1 7 10 :=
  ⟨radiusSize, fineSize,
   widthSize (i := 2) (b := 1) (a := 1) (by decide) rfl,
   widthSize (i := 3) (b := 2) (a := 3) (by decide) rfl,
   widthSize (i := 4) (b := 1) (a := 2) (by decide) rfl,
   mesh Panel.coarse 1 (fun _ => by simp [Panel.coarse]), mesh Panel.fine 2 (fun _ => rfl),
   meshWork, boxes, leaves, progressions⟩

#print axioms dimensions
end Rectangles.Analysis.StageScales
