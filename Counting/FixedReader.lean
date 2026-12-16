import FixedLeaf
import BuildFocus
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Safe Far Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N t k m l r : ℕ} {u : ℝ} {q : Job}

def sample (book : Build.Book) (N t : ℕ) (u : ℝ) (w p : Bool) (T : Cache) : Job → ℂ
  | .whole l r => lookup N u l (r-l) w p T
  | .focused k l r => Build.focus book N t k l r u w p

def fromCache (N : ℕ) (book : Build.Book) (tables : Cache × Cache) : Reader :=
  fun t m w p q j => quant (nodeBits N+2)
    (sample book N t (nodeAngle N t m j) w p (chooseBit tables w) q)

def reader (N : ℕ) : Reader := fromCache N (Build.book N) (both (putAll N))

theorem sampleBound (hn : 2^32 ≤ N) (hm : 0 < m) (hv : Nodal.valid N m q)
    (t : ℕ) (j : Fin 94) (w p : Bool) :
    let x := nodeAngle N t m j
    ‖sample (Build.book N) N t x w p (putAll N w) q - runJob N t m w p q j‖ ≤
      stepSize (nodeBits N+2) + Nodal.tolerance N x := by
  intro x
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  rw [jobAngleEq (by unfold bins; positivity : 0 < bins N m)]
  cases q with
  | whole l r =>
    obtain ⟨hl,hr,hd⟩ := hv
    have he := leafError hn hd (l:=l) (by omega) x w p
    rw [Nat.add_sub_of_le hl] at he
    exact he
  | focused k l r =>
    obtain ⟨hk,ht,hd,hl,hr,ha⟩ := hv
    have hk' : 0 < k := lt_of_lt_of_le (by unfold baseScale rad; positivity) hk
    rw [sample,Build.focusEq hn hk ht hl hr ha (Nodal.nodeClose (by omega) hk' hm hd t j)]
    exact (Nodal.focusBound hn hk ht hl hr ha (Nodal.nodeClose (by omega) hk' hm hd t j) w p).trans
      (le_add_of_nonneg_left (by unfold stepSize; positivity))

theorem splitBudget (N : ℕ) (s : ℝ) :
    stepSize (nodeBits N+2) + (stepSize (nodeBits N+2)+Nodal.tolerance N s) =
      stepSize (nodeBits N) := by
  unfold Nodal.tolerance stepSize
  rw [pow_add,pow_add,mul_inv,mul_inv]
  ring

theorem nodeBound (hn : 2^32 ≤ N) (hm : 0 < m) (hv : Nodal.valid N m q)
    (t : ℕ) (j : Fin 94) (w p : Bool) :
    ‖reader N t m w p q j - runJob N t m w p q j‖ ≤ stepSize (nodeBits N) := by
  simp only [reader,fromCache,bitExact]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (quantBound _ _) (sampleBound hn hm hv t j w p)).trans_eq (splitBudget _ _))

def tailRead (N s : ℕ) (w p : Bool) (T : Cache) (e : ℕ) :=
  let a := start (leafM N) e
  lookup N (angle N s) a (e-a) w p T

theorem targetEq (N s : ℕ) (w p : Bool) :
    Nodal.targetRow N (angle N s) w p = targetRow N s w p := by
  funext i
  have he : Nodal.turns N (angle N s) i = turns N s i := by
    unfold Nodal.turns angle turns; ring
  have ha : Complex.exp (rawPhase N (angle N s) i) = safePoint N s ^ i := by
    rw [← Nodal.phaseEq _ _ _ 0,← phaseEq _ _ _ 0,Nodal.phaseAt,phaseAt,he]
  simp only [Nodal.targetRow,Nodal.source,targetRow,source,kernel,ha]

theorem tailBound (hN : 2^32 ≤ N) {e : ℕ} (he : e ≤ N.sqrt) (s : ℕ) (w p : Bool) :
    ‖tailRead N s w p (putAll N w) e -
      segment (targetRow N s w p) (start (leafM N) e) e‖ ≤ wideTol N s := by
  have ha := startLe (leafM N) e
  have hm : 0 < leafM N := (balanced N).pos
  have hh : e-start (leafM N) e ≤ leafM N := by
    unfold start
    have := Nat.mod_add_div (e-1) (leafM N)
    rw [Nat.mul_comm (leafM N)] at this
    have := Nat.mod_lt (e-1) hm
    omega
  have hu := leafError hN hh (l:=start (leafM N) e) (by omega) (angle N s) w p
  rw [Nat.add_sub_of_le ha,targetEq] at hu
  refine hu.trans (le_trans ?_ (tolWide N s))
  have hk : (1:ℝ) ≤ N.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
  have ht := totalPos N s
  have h1 : margin N s ≤ tolerance N s := by
    unfold margin tolerance
    apply div_le_div_of_nonneg_left (by unfold stepSize; positivity) (by positivity)
    nlinarith
  have h2 := (coeffBudget (by omega : 2 ≤ N) s).trans
    ((div_le_self (by unfold margin stepSize; positivity) hk).trans h1)
  have h3 : stepSize (nodeBits N) ≤ stepSize (coeffBits N) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold nodeBits; omega))
  refine le_trans ?_ (le_trans h3 ((le_mul_of_one_le_left
    (by unfold stepSize; positivity) (by norm_num)).trans h2))
  exact (le_add_of_nonneg_left (by unfold stepSize; positivity)).trans_eq (splitBudget _ _)

end Rectangles.Analysis.Line.Fixed
