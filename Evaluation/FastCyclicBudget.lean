import FastCyclicSpec
namespace Rectangles.Analysis.Digits.Fast.CyclicRow
open Line Line.Fixed Safe Far Finset 
open Nodal (orders)
open scoped ComplexConjugate IntermediateField
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
variable {N n i j k d b m a : ℕ}


-- Count all vector entries, including the zero prefix in each column.
def touches (n N : ℕ) (hn : n = orders) :=
  ∑ p : Bool, ∑ d ∈ Icc 1 2, ∑ a ∈ range (Nat.clog 2 (N+2)+1),
    ∑ i ∈ range (514*Short.radius N+1), ∑ j ∈ range (514*Short.radius N+1),
      (Build.fill (0:Words.Vector) (advance n N a i j d hn p) N.sqrt).cost*n

theorem touchesEq (n N : ℕ) (hn : n = orders) :
    touches n N hn = 4*(precision N+1)*(widthA N)^2*(N.sqrt+1)*n := by
  simp only [touches,(Build.fillSpec _ _ _).2,sum_const,card_range,smul_eq_mul,
    show (univ : Finset Bool).card = 2 by decide,show (Icc 1 2 : Finset ℕ).card = 2 by decide,
    widthA,show Short.radius N = Line.rad N by rfl,precision]
  ring

theorem logBudget (N k : ℕ) :
    (precision N+1)^k ≤ (10*k)^k * Line.rad N := by
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero,one_mul]
    exact Nat.one_le_pow _ _ (by decide)
  let t := (precision N+9)/10
  have hh : precision N+1 ≤ 10*k*2^(t/k) := by
    have h1 := Nat.mod_lt t (Nat.pos_of_ne_zero hk)
    have h2 := Nat.mod_add_div t k
    have h3 := Nat.mul_le_mul_left k (show t/k+1 ≤ 2^(t/k) from Nat.lt_two_pow_self)
    rw [mul_add,mul_one] at h3
    have h4 : precision N ≤ 10*t := by unfold t; omega
    rw [mul_assoc]
    omega
  refine (Nat.pow_le_pow_left hh k).trans ?_
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self t k))

theorem totalBound (n N k : ℕ) (hn : n = orders) (hN : 2^32 ≤ N) :
    touches n N hn * (precision N+1)^k ≤ (80*515^2*n*(10*k)^k)*N := by
  have hr : 1 ≤ Line.rad N := Nat.one_le_pow _ _ (by decide)
  have he : widthA N ≤ 515*Line.rad N := by unfold widthA; omega
  have hk : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hv : (precision N+1)*Line.rad N^3 ≤ 10*N.sqrt :=
    (Nat.mul_le_mul_right _ (show precision N+1 ≤ 2*precision N+69 by omega)).trans (leafDamping hN)
  rw [touchesEq]
  calc
    _ ≤ 4*(precision N+1)*(515*Line.rad N)^2*(2*N.sqrt)*n*((10*k)^k*Line.rad N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)) (by omega))) (logBudget N k)
    _ = (8*515^2*n*(10*k)^k)*(((precision N+1)*Line.rad N^3)*N.sqrt) := by ring
    _ ≤ (8*515^2*n*(10*k)^k)*((10*N.sqrt)*N.sqrt) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)
    _ = (80*515^2*n*(10*k)^k)*(N.sqrt*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem linearSizeAux (n N : ℕ) (hn : n = orders) (hN : 2^32 ≤ N) :
    touches n N hn ≤ (80*515^2*orders)*N := by
  have hh := totalBound n N 0 hn hN
  simp only [pow_zero,mul_one] at hh
  exact hh.trans_eq (congrArg (fun m => 80*515^2*m*N) hn)

theorem linearSize (N : ℕ) (hN : 2^32 ≤ N) :
    touches (Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1) N Catalogue.orderEq ≤
      (80*515^2*orders)*N := by
  exact linearSizeAux _ N Catalogue.orderEq hN

