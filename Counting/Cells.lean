import Mesh
noncomputable section
namespace Rectangles.Analysis.Far
open Safe _root_.Rectangles.Analysis.Tree Geometry Finset
open scoped Classical
variable {N s j : ℕ}

def wt (N : ℕ) (p : Bool) (b : ℕ) : ℂ := if p then (b:ℂ)/Nat.sqrt N else 1
def targetRow (N s : ℕ) (w p : Bool) (b : ℕ) := wt N p b * source N s w b

theorem wtBound (N : ℕ) (p : Bool) {b : ℕ} (h : b ≤ Nat.sqrt N) :
    ‖wt N p b‖ ≤ 1 := by
  unfold wt
  split
  · rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
    by_cases hz : Nat.sqrt N = 0
    · simp [hz]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  · simp

structure CellPlan where
  J : ℝ
  H : ℝ
  D : ℝ

def valid (N : ℕ) (p : CellPlan) :=
  0 < p.J ∧ 0 < p.H ∧ 2 ≤ p.D ∧ (Nat.sqrt N:ℝ)*p.D ≤ p.H*p.J

def plan (S R m : ℝ) : CellPlan := ⟨S*m/2,R/(2*m),R/4⟩

theorem meshValid {S R m : ℝ} (hs : 0 < S) (hr : 8 ≤ R) (hm : 0 < m)
    (hk : (Nat.sqrt N:ℝ) ≤ S) : valid N (plan S R m) := by
  have hp : 0 < R := by linarith
  refine ⟨by dsimp [plan]; positivity,by dsimp [plan]; positivity,by dsimp [plan]; linarith,?_⟩
  dsimp [plan]
  exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ R/4)).trans_eq (by field_simp; ring)

def entry (N s : ℕ) (w p : Bool) (P : CellPlan) (l r : ℕ) :=
  if valid N P ∧ r ≤ Nat.sqrt N ∧
     (r:ℝ) * budgetCell P.D P.H w ≤ tolerance N s then
    block N s P.J P.H w (wt N p) (Ioc l r)
  else segment (targetRow N s w p) l r

theorem entryBound (N s : ℕ) (w p : Bool) (P : CellPlan) (l r : ℕ) :
    ‖entry N s w p P l r - segment (targetRow N s w p) l r‖ ≤ tolerance N s := by
  unfold entry
  split
  · rename_i h
    obtain ⟨⟨hj,hp,hd,hm⟩,hr,he⟩ := h
    have hh : ∀ b ∈ Ioc l r, b ≤ Nat.sqrt N := fun _ hb => (mem_Ioc.mp hb).2.trans hr
    refine (blockError N s w hj hp hd hm _ hh (wt N p) (fun b hb => wtBound N p (hh b hb))).trans ?_
    have hc : (farSet N s P.J P.H (Ioc l r)).card ≤ r :=
      (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
    have hD : 0 < P.D := by linarith
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (by unfold budgetCell capF; split <;> positivity)).trans he
  · rw [sub_self,norm_zero]; exact (tolPos _ _).le

abbrev Plans := ℕ → CellPlan
def store (N s : ℕ) (w p : Bool) (P : Plans) : Tables :=
  let L := balanced N
  ⟨fun b => entry N s w p (P L.top) 0 b,
   fun b => entry N s w p (P L.mid) (b/L.top*L.top) b,
   fun b => entry N s w p (P L.leaf) (b/L.mid*L.mid) b,
   fun e => segment (targetRow N s w p) (start L.leaf e) e⟩

theorem storeBound (N s : ℕ) (w p : Bool) (P : Plans) (e : ℕ) :
    ‖Tree.read (balanced N) (store N s w p P) e - segment (targetRow N s w p) 0 e‖ ≤
      4*tolerance N s := by
  rw [← exactPrefix (balanced N)]
  have ht := tolPos N s
  unfold Tree.read
  split
  · simp; positivity
  · rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    have hz (x : ℂ) : ‖x-x‖ ≤ tolerance N s := by rw [sub_self,norm_zero]; exact ht.le
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (entryBound N s w p _ _ _) (entryBound N s w p _ _ _)) (entryBound N s w p _ _ _)) (hz _)).trans_eq ?_
    ring

theorem readBound (N s : ℕ) (w p : Bool) (P : Plans) (l r : ℕ) :
    ‖interval (balanced N) (store N s w p P) l r - sums (balanced N) (targetRow N s w p) l r‖ ≤
      8*tolerance N s := by
  have ht := tolPos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm,exactPrefix,exactPrefix]
    exact (norm_sub_le _ _).trans ((add_le_add (storeBound N s w p P r)
      (storeBound N s w p P (l-1))).trans_eq (by ring))
  · simp; positivity

abbrev Rows := Bool → Bool → ℂ
def pair (K j : ℕ) (u v : ℂ) (w : Bool) (X Y : Rows) :=
  if w then v * ((j:ℂ)*X false false - K*X false true) +
    u * ((j:ℂ)*Y true false - 2*K*Y true true - j*X true false + K*X true true)
  else u * (X false false - (rightSet K j).card - Y false false)


theorem rowSensitivity {E : ℝ} (he : 0 ≤ E) (K j : ℕ) (u v : ℂ) (w : Bool)
    {X Y X' Y' : Rows}
    (hx : ∀ f p, ‖X f p - X' f p‖ ≤ E) (hy : ∀ f p, ‖Y f p - Y' f p‖ ≤ E) :
    ‖pair K j u v w X Y - pair K j u v w X' Y'‖ ≤ gain K j u v * E := by
  have sm {x y : ℂ} {e : ℝ} (z : ℂ) (h : ‖x-y‖ ≤ e) :
      ‖z*x-z*y‖ ≤ ‖z‖*e := by rw [← mul_sub,norm_mul]; gcongr
  have sub {a b c d : ℂ} {e f : ℝ} (h : ‖a-b‖ ≤ e) (g : ‖c-d‖ ≤ f) :
      ‖a-c-(b-d)‖ ≤ e+f := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add h g)
  have plus {a b c d : ℂ} {e f : ℝ} (h : ‖a-b‖ ≤ e) (g : ‖c-d‖ ≤ f) :
      ‖a+c-(b+d)‖ ≤ e+f := by
    rw [add_sub_add_comm]
    exact norm_add_le_of_le h g
  unfold gain
  cases w
  · have hh := hx false false
    have hh' : ‖X false false - ((rightSet K j).card:ℂ) - (X' false false - ((rightSet K j).card:ℂ))‖ ≤ E := by simpa using hh
    refine (sm u (sub hh' (hy false false))).trans ?_
    have h : (0:ℝ) ≤ (‖v‖*(j+K:ℝ) + ‖u‖*(2*j+3*K:ℝ))*E := by positivity
    linarith only [h]
  · refine (plus (sm v (sub (sm j (hx false false)) (sm K (hx false true))))
      (sm u (plus (sub (sub (sm j (hy true false)) (sm (2*K) (hy true true))) (sm j (hx true false))) (sm K (hx true true))))).trans ?_
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
    linarith only [mul_nonneg (norm_nonneg u) he]

def evaluate (N s : ℕ) (P : Plans) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (store N s f p P) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (store N s f p P) (max 1 (j-K)) ((j-1)/2))

theorem rowEq (N s j : ℕ) (w : Bool) :
    pair (Nat.sqrt N) j (dVal N (safePoint N s) j) (dDot N (safePoint N s) j) w
      (fun f p => left (balanced N) (Nat.sqrt N) j (targetRow N s f p))
      (fun f p => right (balanced N) (Nat.sqrt N) j (targetRow N s f p)) =
    treeQuery (balanced N) N w (safePoint N s) j := by
  have he (f p : Bool) : targetRow N s f p = fun b => wt N p b * source N s f b := rfl
  simp [pair,treeQuery,he,wt,source]

set_option maxHeartbeats 600000 in
theorem evaluateBound (P : Plans) (N s j : ℕ) (w : Bool) :
    ‖evaluate N s P w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*tolerance N s) := by
  have ht := tolPos N s
  rw [← rowEq]
  unfold evaluate amp
  dsimp only
  refine rowSensitivity (by positivity : 0 ≤ 8*tolerance N s) (Nat.sqrt N) j _ _ w ?_ ?_
  · intro f p
    unfold Safe.left
    split
    · exact readBound N s f p P _ _
    · simp; positivity
  · exact fun f p => readBound N s f p P _ _

def layer (N s : ℕ) (P : Plans) (w : Bool) := ∑ j ∈ keys N s, evaluate N s P w j
def input (N : ℕ) (P : Plans) (s : ℕ) := pack (layer N s P false) (layer N s P true)
theorem inputBound (N s : ℕ) (P : Plans) :
    ‖input N P s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖layer N s P w - pruned N w s‖ ≤ Safe.total N s * (8*tolerance N s) := by
    unfold layer keys pruned
    rw [← sum_sub_distrib,Safe.total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => evaluateBound P N s j w))
  rw [input,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold tolerance
  field_simp
  linarith

def cellCount (N : ℕ) (P : Plans) (n : ℕ) :=
  if 2 ≤ N then countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (input N P)) n else 0

theorem cellCountCorrect (P : Plans) {n : ℕ} (hn : n ≤ N) :
    cellCount N P n = ((rectangles n).card : ℤ) := by
  unfold cellCount
  split
  · exact fastCertificate (by assumption) _ _ (fun _ _ _ =>
      (quantBound (places N) _).trans (placesStep N)) (fun i _ => inputBound N i P) hn
  · rw [← Safe.countCorrect hn, Safe.count, ite_eq_right (by assumption)]
#print axioms cellCountCorrect
