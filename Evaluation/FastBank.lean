import FastDispatch
import FastMaterial
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N d e : ℕ}

-- Capture both forward and reverse index tables in the module's operation.
-- Store the evaluated batch separately from the precise reference code.
structure Block (d : ℕ) where
  bound : ℕ
  value : U d → VecZ
  reference : U d → ℕ → VecZ

def Block.get (v : Block d) (H : ℕ) (u : U d) : Code :=
  Cached.stored ⟨v.bound,v.reference u⟩ H (v.value u)

structure Op where
  run : Row → Array (Array Code) → (d : ℕ) → ℕ → Block d

def zeroOp : Op := ⟨fun _ _ _ _ => ⟨0,fun _ => 0,fun _ _ => 0⟩⟩

def prepare (e : ℕ) : Op :=
  match method e with
  | .tensor =>
    if he : 0 < e then
      let r := Mixed.radix he
      let t := Mixed.build r
      ⟨fun row c d H =>
        let a := fun i => atKey row (d/e * (i⁻¹ : U e).val.val)
        let g := fun i : U e => kernel c i
        let A := Tensor.total a
        let B := Tensor.total g
        let v := Tensor.groupArray r t A B H a g
        ⟨e * (A*B),fun u => load v (Mixed.index t (lower e u)),
          fun u b => load (Tensor.groupArray r t A B b a g) (Mixed.index t (lower e u))⟩⟩
    else zeroOp
  | .pair t _ =>
    ⟨fun row c d H =>
      let a := fun i => atKey row (d/e * (i⁻¹ : U e).val.val)
      let g := fun i : U e => kernel c i
      let x := along t a
      let y := along t g
      let row := pairRow t.n (both t.n x) (both t.n y) (H+3) x y
      let v := row false
      let w := row true
      let M := (unitList e).length * ((both t.n (along t a)+1)*(both t.n (along t g)+1))
      ⟨M,(fun u =>
           let p := slot t (lower e u)
           shrink (2^3) (load (if p.1 then w else v) p.2)),fun u b => pairData t a g b (lower e u)⟩⟩
  | .cycle t _ =>
    ⟨fun row c d H =>
      let v := batch t.a t.n d H row c
      ⟨weightBound t d row c,fun u => load v.data (address t (lower e u)),
        fun u b => load (batch t.a t.n d b row c).data (address t (lower e u))⟩⟩

theorem prepareEq (he : 0 < e) (row : Row) (c : Array (Array Code)) (d H : ℕ) :
    ((prepare e).run row c d H).get H = dispatch row c d H e := by
  unfold prepare dispatch
  cases method e with
  | tensor =>
              rw [dite_eq_left he,dite_eq_left he]
              funext u
              simp only [Block.get,Tensor.groupArrayEq,Tensor.cache]
  | pair => rfl
  | cycle => rfl

def ops (N : ℕ) := Array.ofFn fun e : Fin (4*N.sqrt) => prepare e.val

theorem opsEq (hd : d ∈ Ico 1 (4*N.sqrt)) (he : e ∈ factors d) :
    (ops N).getD e zeroOp = prepare e := by
  have hh := List.mem_range.mp (List.mem_filter.mp he).1
  have hu := (mem_Ico.mp hd).2
  simp only [ops,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left
    (show e < 4*N.sqrt by omega),Option.getD_some]

def useOps (bank : Array Op) (row : Row) (c : Array (Array Code)) (d H : ℕ) : U d → Code :=
  let fs := (factors d).map (fun e => ((bank.getD e zeroOp).run row c d H).get H)
  fun u => add row.head (combine fs fun f => f u)

theorem useOpsEq (hd : d ∈ Ico 1 (4*N.sqrt)) (row : Row) (c : Array (Array Code)) (H : ℕ) :
    useOps (ops N) row c d H = schedule row c d H := by
  have h : (factors d).map (fun e => (((ops N).getD e zeroOp).run row c d H).get H) =
      (factors d).map (dispatch row c d H) := by
    apply List.map_congr_left
    intro e he
    have hu := (of_decide_eq_true (List.mem_filter.mp he).2).1
    rw [opsEq hd he]
    exact prepareEq (by omega) _ _ _ _
  unfold useOps schedule
  rw [h]

end Rectangles.Analysis.Digits.Fast.Machine
