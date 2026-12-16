import RoundFrame
noncomputable section
namespace Rectangles.Analysis.Line.Words
open Far Safe Fixed Finset
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {N : ℕ} {i : VecZ} {z : Build.Shape} {key : Build.Key}
def factorGain (e : Fin 2) := Nat.clog 2 ⌈Nodal.mass (Nodal.inversePoly (e.val+1)) Build.Q+1⌉₊
def boxGain := univ.sup factorGain
def powerWidth (N : ℕ) := (2*base N+2)*(Build.Q+Build.D+2)
def boxBits (N : ℕ) := base N + (frac N boxGain + powerWidth N + 1) + powerWidth N + powerWidth N

theorem rawBound (hz : z ∈ shapeCodes N) (hk : key ∈ keysZ N globalCap) (hi : i ∈ boxGrid z)
    (r : Fin 3) (t : Build.Singular Build.Q ⊕ Build.Regular Build.D) :
    holds (boxBits N) (Build.raw Build.Q Build.D (growthR N) (Build.frame N z key) r t i) := by
  let F := Build.frame N z key
  obtain ⟨hg,hu,hv,hw,hinv⟩ := frameCap hz hk hi r
  have hh {x : ℂ} {m : ℕ} (hx : holds (2*base N+2) x) (hm : m ≤ Build.Q+Build.D+2) :
      holds (powerWidth N) (x^m) :=
    widen (power hx m) (Nat.mul_le_mul_left _ hm)
  have hc : holds (2*base N+2) (F.u i) := widen hu (by omega)
  have hd : holds (2*base N+2) (F.v i) := widen hv (by omega)
  have h0 : holds (base N) (guarded F (axesZ r) i) := by
    unfold guarded
    split
    · exact hg
    · exact zero _
  rcases t with ⟨e,k,j⟩|⟨k,j,l⟩
  · rw [Build.raw]
    by_cases h : F.keep i
    · refine mul (mul (mul h0 ?_) (hh hc (by omega))) (hh hd (by omega))
      have he : Nodal.mass (Nodal.inversePoly (e.val+1)) Build.Q + 1 ≤ 2^boxGain :=
        (logCap _).trans (grow (show factorGain e ≤ boxGain from le_sup (f:=factorGain) (mem_univ e)))
      have hp := hh hw (m:=e.val+1+k.val) (by omega)
      refine recCap he hp.2 ?_
      rw [← inv_pow,norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hinv h) _).trans
        ((pow_mul (2:ℝ) (2*base N+2) _).symm.le.trans (grow (Nat.mul_le_mul_left _ (by omega))))
    · change holds _ (guarded F (axesZ r) i * _ * _ * _)
      simp only [guarded,ite_eq_right h,zero_mul]
      exact zero _
  · rw [Build.raw]
    refine mul (mul (mul h0 ?_) (hh hc (by omega))) (hh hd (by omega))
    exact widen (hh hw (by omega)) (by omega)

abbrev FieldNo := Fin (Build.numFields Build.Q Build.D)
def stored (N : ℕ) (z : Build.Shape) (key : Build.Key) (f : FieldNo) :=
  Build.fields Build.Q Build.D (growthR N) (Build.frame N z key) f

theorem fieldCap (hz : z ∈ shapeCodes N) (hk : key ∈ keysZ N globalCap) (hi : i ∈ boxGrid z)
    (f : FieldNo) : holds (boxBits N) (stored N z key f i) :=
  rawBound hz hk hi ((Build.code Build.Q Build.D).symm f).1 ((Build.code Build.Q Build.D).symm f).2

-- The scanner uses only integer additions once it has received each encoded field.
def scanZ (f : VecZ → VecZ) : List VecZ → VecZ → List VecZ
  | [], s => [s]
  | x::xs,s => s :: scanZ f xs (s+f x)

theorem scanEqZ {b : ℕ} (g : FieldZ) (xs : List VecZ) (s : VecZ)
    (hg : ∀ i ∈ xs, exactAt b (g i)) :
    (scanZ (encode b ∘ g) xs s).map (unpack b) = running g xs (unpack b s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [scanZ,running,List.map_cons,ih _ (fun i hi => hg i (List.mem_cons_of_mem _ hi)),
      unpackAdd,Function.comp_apply,exactEncode (hg x List.mem_cons_self)]

def boxRun (N : ℕ) (z : Build.Shape) (key : Build.Key) (c : OrderCode) (f : FieldNo) :=
  scanZ (encode (boxBits N) ∘ stored N z key f) (permZ (2^z.1) (2^z.2) c) 0

theorem permPoint (z : Build.Shape) (c : OrderCode) (h : i ∈ permZ (2^z.1) (2^z.2) c) :
    i ∈ boxGrid z := by
  rw [boxGrid,← (sortedProperties (gridBox (2^z.1) (2^z.2)) (surrogate (2^z.2) c)).1]
  exact List.mem_toFinset.mpr h

theorem slotColumn {n : ℕ} (a b : ℕ) (c : OrderCode) (F : FrameZ)
    (G : Fin n → FieldZ) (f : Fin n) :
    (Build.buildSlot a b c F G).out.sums.getD f.val #[] = columnZ a b (G f) c := by
  rw [Build.slotEq]
  exact tabGet _ _ f.isLt

theorem boxExact (hz : z ∈ shapeCodes N) (hk : key ∈ keysZ N globalCap)
    (c : OrderCode) (f : FieldNo) :
    ((boxRun N z key c f).map (unpack (boxBits N))).toArray =
      (Build.buildSlot (2^z.1) (2^z.2) c (Build.frame N z key)
        (Build.fields Build.Q Build.D (growthR N) (Build.frame N z key))).out.sums.getD f.val #[] := by
  have hh := scanEqZ (b:=boxBits N) (stored N z key f) (permZ (2^z.1) (2^z.2) c)
    0 (fun i hi => (fieldCap hz hk (permPoint z c hi) f).1)
  rw [unpackZero] at hh
  exact (congrArg List.toArray hh).trans
    (slotColumn _ _ _ _ (Build.fields Build.Q Build.D (growthR N) (Build.frame N z key)) f).symm
end Rectangles.Analysis.Line.Words
