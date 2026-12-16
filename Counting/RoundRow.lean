import LineRowOrder
import RoundWidth
import SampleLine
noncomputable section
namespace Rectangles.Analysis.Line.Words
open Far Safe Fixed Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {N a i j n d k : ℕ}

def coords (N a i j : ℕ) := Nodal.nodes (2^a) (growthR N) (lattice N a i j)
def rowGain := Nat.clog 2 ⌈(2:ℝ)*Nodal.orders⌉₊
def rowBits (N : ℕ) := frac N rowGain + (precision N+3)*2 + 1 + precision N

theorem natSize (h : k ≤ N.sqrt) : (k:ℝ) ≤ 2^precision N := by
  exact_mod_cast h.trans ((Nat.sqrt_le_self N).trans (precisionBound N))

theorem coordCap (ha : a ≤ precision N) (hi : i < widthA N) (hj : j < widthA N)
    (hk : k ≤ N.sqrt) (s : Fin Nodal.orders) :
    ‖coords N a i j s + k‖ ≤ 2^(precision N+3) := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  let m := mesh (2^a) (growthR N)
  have hm : 0 < m := by unfold m mesh; positivity
  have ht : m*(128*growthR N) = 2^a := div_mul_cancel₀ _ (by positivity)
  have hv (l : ℕ) (hl : l < widthA N) : |(decode N l:ℝ)*m| ≤ 3*2^a := by
    have hh : |(decode N l:ℝ)| ≤ 257*growthR N := by
      rw [← radEq]
      have h : |decode N l| ≤ 257*(rad N:ℤ) := by
        unfold decode
        unfold widthA at hl
        rw [abs_le]
        constructor <;> omega
      exact_mod_cast h
    rw [abs_mul,abs_of_pos hm]
    exact (mul_le_mul_of_nonneg_right hh hm.le).trans (by nlinarith)
  have hc : ‖lattice N a i j‖ ≤ 6*2^a :=
    (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (hv i hi) (hv j hj)).trans_eq (by ring))
  have hm' : m ≤ 2^a := by nlinarith
  unfold coords Nodal.nodes
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Nodal.onCircle,mul_one,Complex.norm_natCast,
    pow_add (2:ℝ) (precision N) 3]
  change ‖lattice N a i j‖ + |m| + (k:ℝ) ≤ _
  rw [abs_of_pos hm]
  linarith only [hc,hm',grow ha,natSize hk]

def rowCell (N a i j d : ℕ) (p : Bool) (s : Fin Nodal.orders) (k : ℕ) : ℂ :=
  (if p then (k:ℂ) else 1) * Nodal.item (growthR N) (coords N a i j) d k s

theorem rowCellCap (ha : a ≤ precision N) (hi : i < widthA N) (hj : j < widthA N)
    (hd : d ≤ 2) (hk : k ≤ N.sqrt) (p : Bool) (s : Fin Nodal.orders) :
    holds (rowBits N) (rowCell N a i j d p s k) := by
  have hh : holds (precision N) (if p then (k:ℂ) else 1) := by
    cases p
    · exact widen one (Nat.zero_le _)
    · simpa using int (k:ℤ) (b:=precision N) (by simpa using natSize hk)
  rw [rowCell,mul_comm]
  apply mul _ hh
  unfold Nodal.item
  split
  · rename_i h
    let u := coords N a i j s + k
    have hi' : ‖u⁻¹‖ ≤ 2^(precision N+3) := by
      rw [norm_inv]
      exact ((inv_le_comm₀ (by change 0 < ‖coords N a i j s + k‖; linarith)
        (by norm_num : (0:ℝ) < 4)).mpr (by rw [← one_div]; exact h)).trans
        ((by norm_num : (4:ℝ) ≤ 2^2).trans (grow (by omega)))
    have hh' : (2:ℝ)^((precision N+3)*d) ≤ 2^((precision N+3)*2) :=
      grow (Nat.mul_le_mul_left _ hd)
    rw [pow_mul] at hh'
    apply recCap (logCap _)
    · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (coordCap ha hi hj hk s) _).trans hh'
    · rw [← inv_pow,norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hi' _).trans hh'
  · exact zero _

def advance (N a i j d : ℕ) (p : Bool) (k : ℕ) (v : Vector) : Vector :=
  fun s => v s + encode (rowBits N) (rowCell N a i j d p s (k+1))
def rowRun (N a i j d : ℕ) (p : Bool) :=
  scan (0:Vector) (advance N a i j d p) N.sqrt

theorem rowReadout (hn : n ≤ N.sqrt) (a i j d : ℕ) (p : Bool) (s : Fin Nodal.orders) :
    (rowRun N a i j d p).getD n 0 s =
      ∑ k ∈ range n, encode (rowBits N) (rowCell N a i j d p s (k+1)) := by
  let g := fun m : ℕ => fun t : Fin Nodal.orders =>
    ∑ k ∈ range m, encode (rowBits N) (rowCell N a i j d p t (k+1))
  have hs (m : ℕ) : g (m+1) = advance N a i j d p m (g m) := by
    funext t
    simp only [g,advance,sum_range_succ]
  rw [rowRun,scanEq _ _ g (by funext; simp [g]) hs hn]

theorem tabEq (N a i j d n : ℕ) (p : Bool) (s : Fin Nodal.orders) :
    Nodal.tab (growthR N) (coords N a i j) d p n s =
      ∑ k ∈ range n, rowCell N a i j d p s (k+1) := by
  induction n with
  | zero => simp [Nodal.tab]
  | succ n ih =>
    rw [Nodal.tab,Pi.add_apply,ih,sum_range_succ]
    rfl

theorem rowExact (ha : a ≤ precision N) (hi : i < widthA N) (hj : j < widthA N)
    (hd : d ≤ 2) (hn : n ≤ N.sqrt) (p : Bool) :
    (fun s => unpack (rowBits N) ((rowRun N a i j d p).getD n 0 s)) =
      Nodal.tab (growthR N) (coords N a i j) d p n := by
  funext s
  rw [rowReadout hn,unpackSum,tabEq]
  exact sum_congr rfl fun k hk =>
    exactEncode (rowCellCap ha hi hj hd ((show k+1 ≤ n from mem_range.mp hk).trans hn) p s).1
end Rectangles.Analysis.Line.Words
