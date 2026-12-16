import FastRecovery
noncomputable section
namespace Rectangles.Analysis.Safe
open _root_.Rectangles.Analysis.Tree Geometry Finset
open scoped Classical
abbrev Reader := (ℕ → ℂ) → ℂ
def combine (K j : ℕ) (u v : ℂ) (w : Bool) (A B : ℕ → ℂ) (X Y : Reader) :=
  let wt := fun f : ℕ → ℂ => fun b : ℕ => (b:ℂ)/K*f b
  if w then v * ((j:ℂ)*X A - K*X (wt A)) +
    u * ((j:ℂ)*Y B - 2*K*Y (wt B) - j*X B + K*X (wt B))
  else u * (X A - (rightSet K j).card - Y A)

def gain (K j : ℕ) (u v : ℂ) :=
  ‖v‖*(j+K:ℝ) + ‖u‖*(2*j+3*K+2:ℝ)

theorem sensitivity {E : ℝ} (he : 0 ≤ E) (K j : ℕ) (u v : ℂ) (w : Bool)
    (A B : ℕ → ℂ) {X Y X' Y' : Reader}
    (hx : ∀ f, ‖X f - X' f‖ ≤ E) (hy : ∀ f, ‖Y f - Y' f‖ ≤ E) :
    ‖combine K j u v w A B X Y - combine K j u v w A B X' Y'‖ ≤ gain K j u v * E := by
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
  let wt := fun f : ℕ → ℂ => fun b : ℕ => (b:ℂ)/K*f b
  unfold gain
  cases w
  · have hh := hx A
    have hh' : ‖X A - ((rightSet K j).card:ℂ) - (X' A - ((rightSet K j).card:ℂ))‖ ≤ E := by simpa using hh
    refine (sm u (sub hh' (hy A))).trans ?_
    have h : (0:ℝ) ≤ (‖v‖*(j+K:ℝ) + ‖u‖*(2*j+3*K:ℝ))*E := by positivity
    linarith only [h]
  · refine (plus (sm v (sub (sm j (hx A)) (sm K (hx (wt A)))))
      (sm u (plus (sub (sub (sm j (hy B)) (sm (2*K) (hy (wt B)))) (sm j (hx B))) (sm K (hx (wt B)))))).trans ?_
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
    linarith only [mul_nonneg (norm_nonneg u) he]

abbrev Bank := ℕ → (ℕ → ℂ) → Tables
def keys (N s : ℕ) := (indices (Nat.sqrt N)).filter (active N s)
def amp (N s j : ℕ) := gain (Nat.sqrt N) j (dVal N (safePoint N s) j) (dDot N (safePoint N s) j)
def total (N s : ℕ) := ∑ j ∈ keys N s, amp N s j
def tolerance (N s : ℕ) := stepSize (workBits N) / (32*(1+total N s))
theorem totalPos (N s : ℕ) : 0 ≤ total N s := by
  apply sum_nonneg
  intro i _
  unfold amp gain
  positivity
theorem tolPos (N s : ℕ) : 0 < tolerance N s := by
  have := totalPos N s
  unfold tolerance stepSize
  positivity

def Accurate (N : ℕ) (T : Bank) := ∀ s < grid N, ∀ f e,
  ‖Tree.read (balanced N) (T s f) e - Tree.read (balanced N)
    (prepare (balanced N) f f f f) e‖ ≤ 4*tolerance N s

variable {N s : ℕ} {T : Bank}
theorem rangeError (h : Accurate N T) (hs : s < grid N) (l r : ℕ) (f : ℕ → ℂ) :
    ‖interval (balanced N) (T s f) l r - sums (balanced N) f l r‖ ≤ 8*tolerance N s := by
  have hp := tolPos N s
  unfold sums interval
  split
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (h s hs f r) (h s hs f (l-1))).trans_eq (by ring))
  · simp; positivity

def lookup (N : ℕ) (T : Bank) (s : ℕ) (w : Bool) (j : ℕ) :=
  let z := safePoint N s
  let K := Nat.sqrt N
  combine K j (dVal N z j) (dDot N z j) w (fun b => geom (z^b)) (fun b => moment (z^b))
    (fun f => if j ≤ K then interval (balanced N) (T s f) 1 (j-1) else 0)
    (fun f => interval (balanced N) (T s f) (max 1 (j-K)) ((j-1)/2))

theorem lookupError (h : Accurate N T) (hs : s < grid N) (w : Bool) (j : ℕ) :
    ‖lookup N T s w j - treeQuery (balanced N) N w (safePoint N s) j‖ ≤
      amp N s j * (8*tolerance N s) := by
  have hp := tolPos N s
  unfold lookup treeQuery amp
  dsimp only
  apply sensitivity (by positivity : 0 ≤ 8*tolerance N s) _ _ _ _ w _ _
    (X' := left (balanced N) (Nat.sqrt N) j) (Y' := right (balanced N) (Nat.sqrt N) j)
  · intro f
    unfold left
    split
    · exact rangeError h hs _ _ _
    · simp; positivity
  · exact fun f => rangeError h hs _ _ f

def channel (N : ℕ) (T : Bank) (s : ℕ) (w : Bool) := ∑ j ∈ keys N s, lookup N T s w j
def signal (N : ℕ) (T : Bank) (s : ℕ) := pack (channel N T s false) (channel N T s true)

theorem signalError (h : Accurate N T) (hs : s < grid N) :
    ‖signal N T s - prunedData N s‖ ≤ stepSize (workBits N) := by
  have aux (w : Bool) : ‖channel N T s w - pruned N w s‖ ≤ total N s * (8*tolerance N s) := by
    unfold channel keys pruned
    rw [← sum_sub_distrib,total,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => lookupError h hs w j))
  rw [signal,prunedData,pack,pack,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (aux false) (aux true)).trans ?_
  have hp := totalPos N s
  have hq : 0 < stepSize (workBits N) := by unfold stepSize; positivity
  unfold tolerance
  field_simp
  linarith

theorem bankCorrect (hN : 2 ≤ N) (h : Accurate N T) {n : ℕ} (hn : n ≤ N) :
    countFrom N (assembled N (rounded N (wideSpreadMain N)) (signal N T)) n =
    ((rectangles n).card : ℤ) :=
  fastCertificate hN _ _ (fun _ _ _ => (quantBound (places N) _).trans (placesStep N))
    (fun _ hi => signalError h hi) hn

def entryBits (N s : ℕ) := Nat.clog 2 ⌈(tolerance N s)⁻¹⌉₊

theorem entryPrecision (N s : ℕ) : stepSize (entryBits N s) ≤ tolerance N s := by
  have ht := tolPos N s
  have hh : (tolerance N s)⁻¹ ≤ (2:ℝ)^entryBits N s := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈(tolerance N s)⁻¹⌉₊
  simpa [stepSize] using inv_anti₀ (inv_pos.mpr ht) hh

def nearTable (ε : ℝ) (U V : Tables) :=
  close ε V.top U.top ∧ close ε V.mid U.mid ∧ close ε V.low U.low ∧ close ε V.tail U.tail

theorem entriesSuffice (h : ∀ s < grid N, ∀ f, nearTable (tolerance N s) (T s f)
    (prepare (balanced N) f f f f)) : Accurate N T := by
  intro s hs f e
  obtain ⟨a,b,c,d⟩ := h s hs f
  have ht := tolPos N s
  unfold Tree.read
  split
  · simp; positivity
  · rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (a _) (b _)) (c _)) (d _)).trans_eq (by ring)

def quantTable (N : ℕ) : Bank := fun s f =>
  let t := prepare (balanced N) f f f f
  let q := quant (entryBits N s)
  ⟨q ∘ t.top, q ∘ t.mid, q ∘ t.low, q ∘ t.tail⟩

theorem quantTableAccurate (N : ℕ) : Accurate N (quantTable N) := by
  apply entriesSuffice
  intro s _ f
  have hb (g : ℕ → ℂ) : close (tolerance N s) g (quant (entryBits N s) ∘ g) :=
    fun i => (quantBound _ (g i)).trans (entryPrecision N s)
  exact ⟨hb _,hb _,hb _,hb _⟩

def tableCount (N n : ℕ) := if 2 ≤ N then
  countFrom N (assembled N (rounded N (wideSpreadMain N)) (signal N (quantTable N))) n else 0

theorem tableCountCorrect {n : ℕ} (hn : n ≤ N) :
    tableCount N n = ((rectangles n).card : ℤ) := by
  unfold tableCount
  split
  · exact bankCorrect (by assumption) (quantTableAccurate N) hn
  · rw [← countCorrect hn, count, ite_eq_right (by assumption)]

#print axioms tableCountCorrect
end Rectangles.Analysis.Safe
