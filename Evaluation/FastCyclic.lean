import FastBlueBudget
namespace Rectangles.Analysis.Digits.Fast.Blue
open Line Line.Fixed Line.ZTransform Poles Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def padCode (n : ℕ) (f : ℕ → Code) (i : ℕ) := if i < n then f i else num 0
def repeatCode (n : ℕ) (g : ℕ → Code) (i : ℕ) := g (i%n)

def postBits (m A B b : ℕ) :=
  b + extra (2^m*(scaleBound m A B+1)+1+1) + 2

def cyclic (n A B b : ℕ) (f g : ℕ → Code) : Buffer :=
  let m := level n
  let H := postBits m A B b
  let G := firstBits m A B H
  let x := stage m 1 A (padCode n f) G
  let y := stage m 1 B (repeatCode n g) G
  let v := inverseStage m A B H x y
  let q := fromBuffer m (scaleBound m A B) H v
  ⟨Array.ofFn (fun k : Fin n => (divide (q (n+k.val)) (2^m)).eval b),
   x.loads + y.loads + v.loads, x.outputs + y.outputs + v.outputs,
   max x.peak (max (x.data.size+y.peak)
     (max (x.data.size+y.data.size+v.peak) (v.data.size+n)))⟩

theorem postEq (m A B b k : ℕ) (f : ℕ → Code) :
    let H := postBits m A B b
    (divide (fromBuffer m (scaleBound m A B) H (stage m (2^m-1) (scaleBound m A B) f H) k)
      (2^m)).eval b =
    (divide (shared m (2^m-1) (scaleBound m A B) f H k) (2^m)).eval b := by
  intro H
  have hh : b + extra (2^m*(scaleBound m A B+1)+1+1) + 2 ≤ H := le_rfl
  simp only [divide,mul,fromBuffer,shared,Cached.stored,fftCode,inv,ite_eq_left hh]

theorem cyclicEq (n A B b k : ℕ) (f g : ℕ → Code) (hk : k < n) :
    load (cyclic n A B b f g).data k =
      (productCode (level n) A B (padCode n f) (repeatCode n g)
        (postBits (level n) A B b) (n+k)).eval b := by
  simp only [cyclic,loadFn _ hk]
  rw [inverseEq,postEq]
  rfl

noncomputable section
variable {n A B k : ℕ} {f g : ℕ → Code} {x y : ℕ → ℂ}

def circle (n : ℕ) (x y : ℕ → ℂ) (k : ℕ) :=
  ∑ i ∈ range n, x i * y ((n+k-i)%n)

theorem cyclicGood (b : ℕ) (hx : Signal n A f x) (hy : Signal n B g y) (hk : k < n) :
    ‖unpack b (load (cyclic n A B b f g).data k) - circle n x y k‖ ≤ stepSize b := by
  have hn : 0 < n := by omega
  have h := (lengthBound hn).1
  have hp : Signal (2^level n) A (padCode n f) (padded n x) := by
    constructor
    · intro i _
      simp only [padCode,padded]
      split
      · exact hx.good _ (by assumption)
      · simpa using goodNum 0
    · intro i _
      unfold padded
      split
      · exact hx.cap _ (by assumption)
      · rw [norm_zero]; positivity
  have hr : Signal (2^level n) B (repeatCode n g) (fun i => y (i%n)) :=
    ⟨fun i _ => hy.good _ (Nat.mod_lt i hn),fun i _ => hy.cap _ (Nat.mod_lt i hn)⟩
  have hu := productGood (postBits (level n) A B b) hp hr
    (show n+k < 2^level n by omega)
  rw [middle (primitiveRoot (show 0 < 2^level n by positivity)) h hk] at hu
  rw [cyclicEq _ _ _ _ _ _ _ hk]
  exact hu.accurate b

-- A generator enumerates precisely the units. No assumption of cyclicity is
-- made for general moduli.
structure Cycle (e n : ℕ) (a : U e) : Prop where
  pos : 0 < n
  period : a^n = 1
  unique : Set.InjOn (fun i : ℕ => a^i) (↑(range n))
  full : ∀ u ∈ units e, ∃ i < n, a^i = u

theorem convert {e : ℕ} {a : U e} (he : 0 < e) (h : Cycle e n a)
    (X Y : U e → ℂ) (k : ℕ) :
    circle n (fun i => X (a^i)) (fun i => Y (a^i)) k = convolve X Y (a^k) := by
  unfold circle convolve
  apply sum_bij (fun i _ => a^i)
  · exact fun _ _ => memUnits he _
  · exact fun _ hi _ hj hh => h.unique hi hj hh
  · intro u hu
    obtain ⟨i,hi,hu⟩ := h.full u hu
    exact ⟨i,mem_range.mpr hi,hu⟩
  · intro i hi
    have hil := mem_range.mp hi
    have eq : a^((n+k-i)%n) = (a^i)⁻¹*a^k := by
      have red (r : ℕ) : a^(r%n) = a^r := by
        conv_rhs => arg 2; rw [← Nat.mod_add_div r n]
        rw [pow_add,pow_mul,h.period,one_pow,mul_one]
      rw [red,eq_inv_mul_iff_mul_eq,← pow_add,Nat.add_sub_of_le (by omega : i ≤ n+k),
        pow_add,h.period,one_mul]
    exact congrArg (fun u => X (a^i) * Y u) eq

theorem unitGood {e : ℕ} {a : U e} (he : 0 < e) (h : Cycle e n a) (b : ℕ)
    {X Y : U e → ℂ}
    (hx : Signal n A f (fun i => X (a^i))) (hy : Signal n B g (fun i => Y (a^i)))
    (hk : k < n) :
    ‖unpack b (load (cyclic n A B b f g).data k) - convolve X Y (a^k)‖ ≤ stepSize b := by
  rw [← convert he h X Y k]
  exact cyclicGood b hx hy hk

end
end Rectangles.Analysis.Digits.Fast.Blue
