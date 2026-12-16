import FastBlueCode
namespace Rectangles.Analysis.Digits.Fast.Blue
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

-- No evaluator for another transform is stored in this code.
def fromBuffer (m A H : ℕ) (v : Buffer) (i : ℕ) : Code :=
  ⟨2^m*(A+1),fun b => ZTransform.shrink (2^(H-b)) (digitAt m A v i)⟩

theorem bufferRead (m p A H i b : ℕ) (f : ℕ → Code) (hb : b+2 ≤ H) :
    (fromBuffer m A H (stage m p A f H) i).eval b = (shared m p A f H i).eval b := by
  simp only [fromBuffer,shared,Cached.stored,ite_eq_left hb]

def firstBits (m A B H : ℕ) :=
  H + margin m (scaleBound m A B) + extra (2^m*(A+1)+2^m*(B+1)+1) + 2

def inverseStage (m A B H : ℕ) (a b : Buffer) : Buffer :=
  let G := firstBits m A B H
  stage m (2^m-1) (scaleBound m A B)
    (fun i => mul (fromBuffer m A G a i) (fromBuffer m B G b i)) H

theorem inverseEq (m A B H : ℕ) (f g : ℕ → Code) :
    let G := firstBits m A B H
    inverseStage m A B H (stage m 1 A f G) (stage m 1 B g G) =
      stage m (2^m-1) (scaleBound m A B)
        (fun i => mul (shared m 1 A f G i) (shared m 1 B g G i)) H := by
  intro G
  let L := 2^m
  let R := H + margin m (scaleBound m A B)
  have he (i : ℕ) :
      (mul (fromBuffer m A G (stage m 1 A f G) i)
        (fromBuffer m B G (stage m 1 B g G) i)).eval R =
      (mul (shared m 1 A f G i) (shared m 1 B g G i)).eval R := by
    have hh : R + extra (2^m*(A+1)+2^m*(B+1)+1) + 2 ≤ G := le_rfl
    simp only [mul,fromBuffer,shared,Cached.stored,fftCode,ite_eq_left hh]
  have hw :
      (Array.ofFn fun i : Fin L =>
        (mul (fromBuffer m A G (stage m 1 A f G) i.val)
          (fromBuffer m B G (stage m 1 B g G) i.val)).eval R) =
      Array.ofFn fun i : Fin L =>
        (mul (shared m 1 A f G i.val) (shared m 1 B g G i.val)).eval R := by
    simp only [he]
  unfold inverseStage stage
  dsimp only
  exact congrArg (fun y => ZTransform.build (2^R) L
    (Array.ofFn fun i : Fin L => (Digits.phase L ((2^m-1)*i.val)).eval R) y m 0 1) hw

def finalBits (m A b : ℕ) :=
  let c := 2^m*(scaleBound m A 0+1)
  b + extra (1+c*1+1) + extra (c+1+1) + 2

def finishAt (m n A H b : ℕ) (v : Buffer) (k : ℕ) :=
  let q := fromBuffer m (scaleBound m A 0) H v (n+k)
  (mul (Digits.phase (2*n) (k^2)) (divide q (2^m))).eval b

def execute (n A b : ℕ) (f : ℕ → Code) : Buffer :=
  let m := level n
  let H := finalBits m A b
  let G := firstBits m A 0 H
  let x := stage m 1 A (inputCode n f) G
  let y := stage m 1 0 (chirpCode n) G
  let v := inverseStage m A 0 H x y
  ⟨Array.ofFn (fun k : Fin n => finishAt m n A H b v k.val),
   x.loads + y.loads + v.loads, x.outputs + y.outputs + v.outputs,
   max x.peak (max (x.data.size+y.peak)
     (max (x.data.size+y.data.size+v.peak) (v.data.size+n)))⟩

theorem lastEq (m n A b k : ℕ) (f : ℕ → Code) :
    let H := finalBits m A b
    finishAt m n A H b (stage m (2^m-1) (scaleBound m A 0) f H) k =
      (mul (Digits.phase (2*n) (k^2))
        (divide (shared m (2^m-1) (scaleBound m A 0) f H (n+k)) (2^m))).eval b := by
  intro H
  let c := 2^m*(scaleBound m A 0+1)
  have hh : b + extra (1+c*1+1) + extra (c+1+1) + 2 ≤ H := le_rfl
  unfold c at hh
  simp only [finishAt,divide,mul,fromBuffer,shared,Cached.stored,fftCode,Digits.phase,inv,ite_eq_left hh]

theorem executeEq (n A b k : ℕ) (f : ℕ → Code) (hk : k < n) :
    load (execute n A b f).data k =
      (transformCode n A f (finalBits (level n) A b) k).eval b := by
  simp only [execute,loadFn _ hk]
  rw [inverseEq,lastEq]
  rfl

theorem executeGood {n A k : ℕ} {f : ℕ → Code} {x : ℕ → ℂ}
    (b : ℕ) (h : Signal n A f x) (hk : k < n) :
    ‖unpack b (load (execute n A b f).data k) -
      ∑ i ∈ Finset.range n, x i * ((root (2*n)^2)^k)^i‖ ≤ stepSize b := by
  rw [executeEq _ _ _ _ _ hk]
  exact (codeGood _ h hk).accurate b

end Rectangles.Analysis.Digits.Fast.Blue
