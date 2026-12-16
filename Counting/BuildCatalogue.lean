import FastReaderTypes
import BuildBank
noncomputable section
namespace Rectangles.Analysis.Line.Build
open Finset Safe Far
open scoped Classical
variable {N A B n : ℕ}

def frame (N : ℕ) (z : Shape) (k : Key) :=
  makeFrame N oneZ (secondZ (2^z.2)) (firstZ (2^z.1)) k

def shapeWork (N M : ℕ) (z : Shape) (G : FrameZ → Fin n → FieldZ) :=
  let a := 2^z.1
  let b := 2^z.2
  (dirRun a b).cost + ∑ k ∈ keysZ N M, ∑ c ∈ orderCodes a b,
    (buildSlot a b c (frame N z k) (G (frame N z k))).cost

def catalogueWork (N M : ℕ) (G : FrameZ → Fin n → FieldZ) :=
  ∑ z ∈ shapeCodes N, shapeWork N M z G

theorem keysPos (N M : ℕ) : (keysZ N M).Nonempty := by
  refine ⟨((0,0),(0,0)),?_⟩
  simp only [keysZ,alphabetZ,axisZ,mem_product,mem_Icc]
  omega

theorem shapeWorkBound (hn : 2^32 ≤ N) (M : ℕ) (z : Shape) (hz : z ∈ shapeCodes N)
    (G : FrameZ → Fin n → FieldZ) :
    shapeWork N M z G ≤ (16*precision N+19+3*n)*
      storeSize N M (2^z.1) (2^z.2) (fun _ _ => 0) := by
  let a := 2^z.1
  let b := 2^z.2
  let I := keysZ N M
  let J := orderCodes a b
  let u := (dirRun a b).cost
  have hp : 1 ≤ I.card := card_pos.mpr (keysPos N M)
  have hq : 1 ≤ J.card := card_pos.mpr ⟨_,codeMem a b 0 0⟩
  have hu : u ≤ ∑ _k ∈ I, ∑ _c ∈ J, u := by
    simp only [sum_const,smul_eq_mul]
    exact (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_mul_of_pos_left _ hp)
  have hs := (mem_filter.mp hz).2
  have hd := dirBound hn hs
  have ht := (sizeDepth hn hs).2.2
  unfold shapeWork storeSize
  dsimp only
  refine (Nat.add_le_add_right hu _).trans ?_
  simp only [I,J,a,b,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro c _
  rw [columnZ,List.size_toArray,runningSize,permLength]
  have hb := slotBound a b c (frame N z k) (G (frame N z k))
  have hh := hb.trans (Nat.mul_le_mul_right _
    (show 4*Nat.clog 2 (gridBox a b).card+9+3*n ≤ 4*precision N+9+3*n by
      change Nat.clog 2 (gridBox a b).card ≤ precision N at ht; omega))
  exact (add_le_add hd hh).trans_eq (by ring)

theorem catalogueWorkBound (hn : 2^32 ≤ N) (M : ℕ) (G : FrameZ → Fin n → FieldZ) :
    catalogueWork N M G ≤ (16*precision N+19+3*n)*(Nodal.bankConstant M*N) := by
  have hh := Nodal.catalogueLinear (univ : Finset Unit) M (fun _ _ _ _ => 0) (N:=N) (by omega)
  simp only [catalogueSize,show (univ : Finset Unit) = {()} by decide,sum_singleton,card_singleton,
    one_mul] at hh
  refine le_trans ?_ (Nat.mul_le_mul_left _ hh)
  rw [mul_sum]
  exact sum_le_sum fun z hz => shapeWorkBound hn M z hz G

-- Count seed writes and the actual scan transitions used to make each array.
def fill {α : Type} (a : α) (step : ℕ → α → α) : ℕ → Run (Array α)
  | 0 => ⟨#[a],1⟩
  | k+1 =>
    let t := fill a step k
    ⟨t.out.push (step k (t.out.getD k a)),t.cost+1⟩

theorem fillSpec {α : Type} (a : α) (step : ℕ → α → α) (k : ℕ) :
    (fill a step k).out = scan a step k ∧ (fill a step k).cost = k+1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp only [fill,scan,ih.1,ih.2,and_self]

def fillRow (N d a i j : ℕ) (p : Bool) :=
  fill (0:Words.Vector) (Words.advance N a i j d p) N.sqrt

def rowCube (N d : ℕ) (p : Bool) :=
  Array.ofFn fun a : Fin (precision N+1) =>
    Array.ofFn fun i : Fin (widthA N) =>
      Array.ofFn fun j : Fin (widthA N) => (fillRow N d a i j p).out

theorem rowCubeEq (N d : ℕ) (p : Bool) : rowCube N d p = Nodal.cube N d p := by
  simp only [rowCube,fillRow,(fillSpec _ _ _).1,Nodal.cube,Words.rowRun]

def fillPowers (N j : ℕ) := fill (0:ℂ) (fun i a => a + (i:ℂ)^j) (N.sqrt+1)
theorem powersEq (N : ℕ) :
    (Array.ofFn fun j : Fin (Nodal.orders+1) => (fillPowers N j).out) = Nodal.powersTable N := by
  simp only [fillPowers,(fillSpec _ _ _).1,Nodal.powersTable]

def rowWork (N : ℕ) :=
  (∑ p : Bool, ∑ d ∈ Icc 1 2, ∑ a ∈ range (precision N+1),
     ∑ i ∈ range (widthA N), ∑ j ∈ range (widthA N), (fillRow N d a i j p).cost) +
  ∑ j ∈ range (Nodal.orders+1), (fillPowers N j).cost

theorem rowWorkEq (N : ℕ) :
    rowWork N = 4*(precision N+1)*(widthA N)^2*(N.sqrt+1) + (Nodal.orders+1)*(N.sqrt+2) := by
  simp only [rowWork,fillRow,fillPowers,(fillSpec _ _ _).2,sum_const,card_range,smul_eq_mul,
    show (univ : Finset Bool).card = 2 by decide,show (Icc 1 2 : Finset ℕ).card = 2 by decide]
  ring

theorem rowWorkBound (hn : 2^32 ≤ N) :
    rowWork N ≤ (8*515^2+2*(Nodal.orders+1))*N := by
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  have he : widthA N ≤ 515*rad N := by unfold widthA; omega
  have hk : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hm : (precision N+1)*rad N^2 ≤ N.sqrt := by
    have hu := (scaleFacts hn).2
    have hlim : precision N+1 ≤ 10*rad N := by
      unfold rad
      have : (precision N+9)/10 < 2^((precision N+9)/10) := Nat.lt_two_pow_self
      omega
    linarith only [Nat.mul_le_mul_right (rad N^2) hlim,hu,Nat.zero_le (rad N^3)]
  rw [rowWorkEq,add_mul _ _ N]
  apply Nat.add_le_add
  · have hh := Nat.mul_le_mul (Nat.mul_le_mul_left (precision N+1) (Nat.pow_le_pow_left he 2))
      (show N.sqrt+1 ≤ 2*N.sqrt by omega)
    have hx := Nat.mul_le_mul_right N.sqrt hm
    nlinarith only [hh,Nat.sqrt_le N,hx]
  · have hx : N.sqrt+2 ≤ 2*N := by have := Nat.sqrt_le_self N; omega
    exact (Nat.mul_le_mul_left _ hx).trans_eq (by ring)

end Rectangles.Analysis.Line.Build
