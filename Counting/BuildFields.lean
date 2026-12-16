import BuildCatalogue
noncomputable section
namespace Rectangles.Analysis.Line.Build
open Finset Safe Far Polynomial
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
section
variable (Q D : ℕ)
abbrev Singular := Fin 2 × Fin Q × Fin Q
abbrev Regular := Fin D × Fin D × Fin D
abbrev Tag := Fin 3 × (Singular Q ⊕ Regular D)
abbrev numFields := 3 * (2*(Q*Q) + D*(D*D))

def pairEquiv (m r : ℕ) := (Equiv.prodCongr (Equiv.refl (Fin m))
  (finProdFinEquiv (m:=r) (n:=r))).trans finProdFinEquiv
def code : Tag Q D ≃ Fin (numFields Q D) :=
  (Equiv.prodCongr (Equiv.refl (Fin 3))
    ((Equiv.sumCongr (pairEquiv 2 Q) (pairEquiv D D)).trans finSumFinEquiv)).trans finProdFinEquiv

def raw (R : ℝ) (F : FrameZ) (a : Fin 3) : Singular Q ⊕ Regular D → FieldZ
  | .inl (e,k,j) => fun i =>
    (guarded F (axesZ a) i *
      Nodal.factor R (Nodal.inversePoly (e.val+1)) (6*Nodal.orders) (e.val+1) k.val (F.w i)) *
    (F.u i)^j.val * (F.v i)^(k.val-j.val)
  | .inr (k,j,r) => fun i =>
    (guarded F (axesZ a) i * F.w i^(k.val-j.val)) * F.u i^r.val * F.v i^(j.val-r.val)

def fields (R : ℝ) (F : FrameZ) (b : Fin (numFields Q D)) : FieldZ :=
  let t := (code Q D).symm b
  raw Q D R F t.1 t.2

def concrete (R : ℝ) (s : SliceZ) (F : FrameZ) :=
  (buildSlot s.A s.B (Nodal.prepare s).code F (fields Q D R F)).out

def readField (T : Slot) (h : Nodal.Address) (a : Fin 3) (t : Singular Q ⊕ Regular D) :=
  Nodal.cachedInterval h (T.sums.getD (code Q D (a,t)).val #[])

theorem readFieldEq (R : ℝ) (s : SliceZ) (F : FrameZ) (a : Fin 3) (t : Singular Q ⊕ Regular D) :
    readField Q D (concrete Q D R s F) (Nodal.prepare s) a t =
      intervalRead s.A s.B (raw Q D R F a t) s.a s.b s.l s.r := by
  have he := slotRead s F (fields Q D R F) (code Q D (a,t))
  unfold readField concrete
  simpa only [fields,Equiv.symm_apply_apply] using he

end
abbrev Q := 6*Nodal.orders
abbrev D := Nodal.orders
def singIndex (e : Fin 2) (k j : ℕ) : Singular Q :=
  (e,⟨k%Q,Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos Nodal.steps))⟩,⟨j%Q,Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos Nodal.steps))⟩)

def regIndex (k j r : ℕ) : Regular D :=
  (⟨k%D,Nat.mod_lt _ (Nat.succ_pos _)⟩,⟨j%D,Nat.mod_lt _ (Nat.succ_pos _)⟩,
    ⟨r%D,Nat.mod_lt _ (Nat.succ_pos _)⟩)

def evalSing (T : Slot) (h : Nodal.Address) (a : Fin 3) (x y z : ℂ) (e : Fin 2) :=
  (z^(e.val+1))⁻¹ * ∑ k ∈ range Q, (Nodal.inversePoly (e.val+1)).coeff k *
    ∑ j ∈ range (k+1), (x^j*y^(k-j)*k.choose j) * readField Q D T h a (.inl (singIndex e k j))

theorem evalSingEq (R : ℝ) (s : SliceZ) (F : FrameZ) (a : Fin 3) (x y z : ℂ) (e : Fin 2) :
    evalSing (concrete Q D R s F) (Nodal.prepare s) a x y z e =
      Nodal.singularRead R s F (axesZ a) x y z (e.val+1) := by
  unfold evalSing Nodal.singularRead
  refine congrArg (fun t : ℂ => (z^(e.val+1))⁻¹ * t) ?_
  apply sum_congr rfl
  intro k hk
  refine congrArg (fun t : ℂ => (Nodal.inversePoly (e.val+1)).coeff k * t) ?_
  unfold powTwoRead combineZ
  apply sum_congr rfl
  intro j hj
  have h1 : k < Q := mem_range.mp hk
  have h2 : j < Q := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) h1
  simp only [readFieldEq,raw,singIndex,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2]

def evalReg (T : Slot) (h : Nodal.Address) (a : Fin 3) (x y z : ℂ) (P : ℂ[X]) :=
  ∑ k ∈ range D, P.coeff k * (z^k * ∑ j ∈ range (k+1), (k.choose j:ℂ) *
    ∑ r ∈ range (j+1), (x^r*y^(j-r)*j.choose r) * readField Q D T h a (.inr (regIndex k j r)))

theorem evalRegEq (R : ℝ) (s : SliceZ) (F : FrameZ) (a : Fin 3) (x y z : ℂ) (P : ℂ[X]) :
    evalReg (concrete Q D R s F) (Nodal.prepare s) a x y z P =
      threeRead s (guarded F (axesZ a)) F.u F.v F.w x y z P D := by
  unfold evalReg threeRead
  apply sum_congr rfl
  intro k hk
  refine congrArg (fun t : ℂ => P.coeff k * t) ?_
  unfold powThreeRead
  refine congrArg (fun t : ℂ => z^k * t) ?_
  apply sum_congr rfl
  intro j hj
  refine congrArg (fun t : ℂ => (k.choose j:ℂ) * t) ?_
  unfold powTwoRead combineZ
  apply sum_congr rfl
  intro r hr
  have h1 : k < D := mem_range.mp hk
  have h2 : j < D := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) h1
  have h3 : r < D := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hr)) h2
  simp only [readFieldEq,raw,regIndex,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3]

def evaluate (T : Slot) (h : Nodal.Address) (c : Fin 3 → ℂ) (w : Bool) (R : ℝ) (x y z : ℂ) :=
  ∑ a, c a * (smooth w 0 * evalSing T h a x y z 1 +
    deriv (smooth w) 0 * evalSing T h a x y z 0 +
    evalReg T h a x y z (Nodal.regular w R))

theorem evaluateEq (s : SliceZ) (F : FrameZ) (c : Fin 3 → ℂ) (w : Bool) (R : ℝ) (x y z : ℂ) :
    evaluate (concrete Q D R s F) (Nodal.prepare s) c w R x y z =
    Nodal.linearRead s F axesZ c w R x y z := by
  simp only [evaluate,evalSingEq,evalRegEq]
  rfl
end Rectangles.Analysis.Line.Build
