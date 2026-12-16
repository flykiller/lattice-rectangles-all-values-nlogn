import FixedWidth
import PaperSchedule
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Far Safe Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
set_option maxRecDepth 8192
variable {N n : ℕ}

-- All constants below are independent of N.
section
variable (q r : ℕ)

def tableWork (N : ℕ) :=
  dimCount N ^ 2 +
  Build.catalogueWork N globalCap (Build.fields q r (growthR N)) +
  Build.rowWork N + work N false + work N true

def shapeConstant := 81*30^4*4
def boxConstant := (35+3*(Build.numFields q r))*Nodal.bankConstant globalCap
def stripConstant := 8*515^2+2*(Nodal.orders+1)
def leafConstant := keyConstant*Nodal.leafColumns*3*2048
def workConstant := shapeConstant + boxConstant q r + stripConstant + leafConstant + leafConstant

theorem dimensionBound (hn : 2 ≤ N) : dimCount N ^ 2 ≤ shapeConstant * N := by
  let p := precision N
  have he : 2^p ≤ 4*N := by
    have hp := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ N+2 by omega)
    have ht := Nat.pow_pred_clog_lt_self 2 (show 1 < N+2 by omega)
    unfold p precision
    rw [← Nat.succ_pred_eq_of_pos hp,pow_succ]; omega
  have hd : dimCount N ≤ 9*(p+1) := by unfold dimCount p; omega
  have hc : (p+1)^2 ≤ (p+1)^4*2^(13*p/15) :=
    (pow_le_pow_right₀ (by omega : 1 ≤ p+1) (by decide : 2 ≤ 4)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  refine (Nat.pow_le_pow_left hd 2).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left (9^2)
    (hc.trans ((Nodal.slack p).trans (Nat.mul_le_mul_left _ he)))).trans_eq
    (by unfold shapeConstant; ring)

theorem tableBound (hn : 2^32 ≤ N) :
    tableWork q r N ≤ workConstant q r*N*(precision N+1) := by
  have hN : 2 ≤ N := by omega
  have aux {a c : ℕ} (h : a ≤ c*N) : a ≤ c*N*(precision N+1) :=
    h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hb : Build.catalogueWork N globalCap (Build.fields q r (growthR N)) ≤
      boxConstant q r*N*(precision N+1) := by
    refine (Build.catalogueWorkBound hn _ _).trans ?_
    have hh (t p : ℕ) : 16*p+19+3*t ≤ (35+3*t)*(p+1) := by nlinarith
    have ht := hh (Build.numFields q r) (precision N)
    exact (Nat.mul_le_mul_right _ ht).trans_eq (by unfold boxConstant; ring)
  unfold tableWork workConstant
  simp only [add_mul]
  exact add_le_add (add_le_add (add_le_add
    (add_le_add (aux (dimensionBound hN)) hb) (aux (Build.rowWorkBound hn)))
    (aux (workBound hN false))) (aux (workBound hN true))

def boxEntries (N : ℕ) := catalogueSize (univ : Finset (Fin (Build.numFields q r))) N globalCap
  (fun i z k => Build.fields q r (growthR N) (Build.frame N z k) i) +
  Nodal.rankEntries N globalCap (Build.frame N)

theorem boxBound (hn : 2 ≤ N) :
    boxEntries q r N ≤ ((Build.numFields q r)+2)*Nodal.bankConstant globalCap*N := by
  have ht := Nodal.catalogueLinear (univ : Finset (Fin (Build.numFields q r))) globalCap
    (fun i z k => Build.fields q r (growthR N) (Build.frame N z k) i) hn
  rw [card_univ,Fintype.card_fin] at ht
  exact (add_le_add ht (Nodal.rankLinear globalCap (Build.frame N) hn)).trans_eq (by ring)

-- Membership in the schedule is independent of the coefficient values.
end

theorem scheduleBound (hn : 2^32 ≤ N) :
    readerJobs (reader N) N ≤ 18944000*N :=
  (readerJobsEq (reader N) N).le.trans (jobSharp hn)

theorem result (hn : 2^32 ≤ N) (h : n ≤ N) :
    count N n = ((rectangles n).card : ℤ) ∧
    tableWork Build.Q Build.D N ≤ workConstant Build.Q Build.D*N*(precision N+1) ∧
    readerJobs (reader N) N ≤ 18944000*N ∧
    boxEntries Build.Q Build.D N ≤ (Build.numFields Build.Q Build.D+2)*Nodal.bankConstant globalCap*N ∧
    signedBits N ≤ 21*precision N + 3*(2*precision N/5) + 131 + matrixBits + Nat.clog 2 Nodal.orders ∧
    ∀ k w p d j i, d < Nodal.orders → i ≤ leafM N →
      fits (signedBits N) ((write N k w p d j).out.getD i 0) := by
  exact ⟨countCorrect h,tableBound _ _ hn,scheduleBound hn,boxBound _ _ (by omega),signedLinear (by omega),
    fun k w p _ j _ hd hi => prefixFits hn hi w p k hd j⟩
end Rectangles.Analysis.Line.Fixed
