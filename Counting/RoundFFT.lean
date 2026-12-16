import FastRecovery
noncomputable section
namespace Rectangles.Analysis.SharedFFT
open Radix
set_option maxHeartbeats 600000
structure Buffer where
  data : Array ℂ
  loads : ℕ
  outputs : ℕ

-- Both recursive calls produce arrays. Each subtransform is evaluated once.
-- Offsets and strides refer directly to the original input.
def build (B : ℕ) (T : ℕ → ℂ) (x : ℕ → ℂ) : ℕ → ℕ → ℕ → Buffer
  | 0, a, _ => ⟨#[x a],1,0⟩
  | d+1, a, s =>
    let l := build B T x d a (s*2)
    let r := build B T x d (a+s) (s*2)
    let y := Array.ofFn fun i : Fin (2^(d+1)) =>
      let k := i.val % 2^d
      quant B (l.data.getD k 0 + T (s*i.val) * r.data.getD k 0)
    ⟨y,l.loads+r.loads,l.outputs+r.outputs+2^(d+1)⟩

theorem charges (B : ℕ) (T x : ℕ → ℂ) (d a s : ℕ) :
    let b := build B T x d a s
    b.data.size = 2^d ∧ b.loads = 2^d ∧ b.outputs = d*2^d := by
  induction d generalizing a s with
  | zero => simp [build]
  | succ d ih =>
    simp only [build,Array.size_ofFn,(ih _ _).2.1,(ih _ _).2.2,true_and]
    rw [pow_succ]
    constructor <;> ring

def phases (B d : ℕ) (z : ℂ) : Array ℂ :=
  Array.ofFn fun k : Fin (2^d) => quant B (z^k.val)
def phaseAt (d : ℕ) (t : Array ℂ) (i : ℕ) := t.getD (i % 2^d) 0

theorem fromArray {m k : ℕ} (f : Fin m → ℂ) (hk : k < m) :
    (Array.ofFn f).getD k 0 = f ⟨k,hk⟩ := by
  simp [Array.getD_eq_getD_getElem?,hk]

theorem period {z : ℂ} {m : ℕ} (hz : z^m = 1) (k : ℕ) :
    z^(k % m) = z^k := by
  conv_rhs => arg 2; rw [← Nat.mod_add_div k m]
  rw [pow_add,pow_mul,hz,one_pow,mul_one]

theorem phaseEq {z : ℂ} {d : ℕ} (hz : z^(2^d) = 1) (B i : ℕ) :
    phaseAt d (phases B d z) i = quant B (z^i) := by
  rw [phaseAt,phases,fromArray _ (Nat.mod_lt _ (by positivity))]
  simp only [period hz]

theorem value (B : ℕ) (T x : ℕ → ℂ) (z : ℂ) (ht : ∀ i, T i = quant B (z^i))
    (d a s k : ℕ) (hk : k < 2^d) :
    (build B T x d a s).data.getD k 0 =
      fft B d (z^s) (fun i => x (a+s*i)) k := by
  induction d generalizing a s k with
  | zero =>
    rw [show k = 0 by simpa using hk]
    simp [build,fft,Array.getD_eq_getD_getElem?]
  | succ d ih =>
    rw [build,fft]
    dsimp only
    rw [fromArray _ hk]
    dsimp only
    have hm := Nat.mod_lt k (by positivity : 0 < 2^d)
    rw [ih _ _ _ hm,ih _ _ _ hm,ht,pow_mul z s 2,pow_mul z s k]
    simp only [show ∀ i, a+s*2*i = a+s*(2*i) by intro; ring,
      show ∀ i, a+s+s*2*i = a+s*(2*i+1) by intro; ring]

def transform (B d : ℕ) (z : ℂ) (x : ℕ → ℂ) :=
  let t := phases B d z
  build B (phaseAt d t) x d 0 1

theorem transformEq {d : ℕ} {z : ℂ} (hz : z^(2^d) = 1) (B : ℕ) (x : ℕ → ℂ) (k : ℕ)
    (hk : k < 2^d) :
    (transform B d z x).data.getD k 0 = fft B d z x k := by
  simpa only [transform,pow_one,one_mul,zero_add] using
    value B _ x z (phaseEq hz B) d 0 1 k hk

theorem transformCost (B d : ℕ) (z : ℂ) (x : ℕ → ℂ) :
    let r := transform B d z x
    (phases B d z).size = 2^d ∧ r.data.size = 2^d ∧
    r.loads = 2^d ∧ r.outputs = d*2^d :=
  ⟨Array.size_ofFn,charges _ _ _ _ _ _⟩

theorem periodic {d : ℕ} {z : ℂ} (hz : z^(2^d) = 1) (B : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    fft B d z x (k % 2^d) = fft B d z x k := by
  cases d with
  | zero => rfl
  | succ d =>
    have h : 2^d ∣ 2^(d+1) := pow_dvd_pow _ (Nat.le_succ _)
    rw [fft,fft,period hz,Nat.mod_mod_of_dvd _ h]

def correction (N : ℕ) (y : ℕ → ℂ) :=
  transform (Safe.workBits N) (Safe.levels N) (root (grid N))⁻¹ y

def collect (N : ℕ) (main y : ℕ → ℂ) :=
  let t := correction N y
  fun k => quant (Safe.places N) (main k +
    Safe.scaleOut N k * t.data.getD (k % grid N) 0)

theorem collectEq {N : ℕ} (hN : 2 ≤ N) (main y : ℕ → ℂ) :
    collect N main y = Safe.assembled N main y := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hp : (root (grid N))⁻¹ ^ (2^Safe.levels N) = 1 := by
    change (root (grid N))⁻¹ ^ grid N = 1
    rw [inv_pow,(Poles.primitiveRoot hm).pow_eq_one,inv_one]
  funext k
  unfold collect correction Safe.assembled Safe.recoverFFT
  rw [show k % grid N = k % 2^Safe.levels N from rfl,transformEq hp _ _ _ (Nat.mod_lt k hm),periodic hp]

theorem stages {N : ℕ} (hN : 2 ≤ N) : Safe.levels N ≤ precision N + 2 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  exact (gridBounds N hN).2.1.trans ((Nat.mul_le_mul_left 4 (precisionBound N)).trans_eq (by ring))

theorem correctionCost {N : ℕ} (hN : 2 ≤ N) (y : ℕ → ℂ) :
    let r := correction N y
    r.data.size = grid N ∧ r.loads = grid N ∧ r.outputs = Safe.levels N*grid N ∧
    r.outputs ≤ 4*N*(precision N+2) := by
  have he := (transformCost (Safe.workBits N) (Safe.levels N) (root (grid N))⁻¹ y).2
  exact ⟨he.1,he.2.1,he.2.2,he.2.2.le.trans ((Nat.mul_le_mul (stages hN) (gridBounds N hN).2.1).trans_eq
    (Nat.mul_comm _ _))⟩
end Rectangles.Analysis.SharedFFT
