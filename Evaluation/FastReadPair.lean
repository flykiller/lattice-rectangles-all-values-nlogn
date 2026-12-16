import FastReadWorld

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

def combine (o : Binary) (k : ℕ) : Fragment where
  code a c := o.emit a c k (k+1) k
  cost a c := Binary.charge a c k (k+1) k
  length _ c ha := o.lenLe ha c k (k+1) k
  cubic c := Cubic.step c k (k+1) k

theorem narrowPair (hf : W.Narrow f) (hg : W.Narrow g) :
    ∃ D, ∀ x, 2^32 ≤ W.N x →
      Width.Small (D*precision (W.N x)) (f x) ∧ Width.Small (D*precision (W.N x)) (g x) := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨e,j⟩ := hg
  exact ⟨max d e, fun x hn ↦ ⟨(h x hn).up (Nat.mul_le_mul_right _ (le_max_left _ _)),
    (j x hn).up (Nat.mul_le_mul_right _ (le_max_right _ _))⟩⟩

theorem precRoom {D : ℕ} (hn : 2^32 ≤ N) (hc : D+3 ≤ c) :
    D*precision N+2 < c*precision N := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have ht := Nat.mul_le_mul_right (precision N) hc
  rw [Nat.add_mul] at ht
  omega

theorem Reads.pair (hf : W.Reads f) (hg : W.Reads g)
    (o : Binary) (hv : ∀ x, o.valid (g x)) :
    W.Reads (fun x ↦ o.value (f x) (g x)) := by
  obtain ⟨D,hD⟩ := narrowPair hf.narrow hg.narrow
  constructor
  · refine ⟨2*D+2,?_⟩
    intro x hn
    obtain ⟨h1,h2⟩ := hD x hn
    have hp : 0 < precision (W.N x) := Nat.clog_pos (by decide) (by omega)
    refine (o.small h1 h2 (hv x)).up ?_
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · intro k hk
    obtain ⟨u,L,C,h₁⟩ := hf.build k hk
    obtain ⟨v,R,B,h₂⟩ := hg.build (k+1) (by omega)
    refine ⟨u.seq (v.seq (combine o k)),max (k+2) (max L R),max (D+3) (max C B),?_⟩
    intro x hL a c w m s M hC hz hr h
    obtain ⟨h1,h2⟩ := hD x hz.large
    apply (h₁ x (by omega) (by omega) hz hr h).seq
    rintro t T ht ⟨hT,st⟩
    apply (h₂ x (by omega) (by omega) hz ht (W.keep hk h st)).seq
    rintro r U hu ⟨hU,su⟩
    have hl := (su k (by omega) (Or.inl (Nat.lt_succ_self _))).trans hT
    have hj : k+1 < W.N x := by omega
    obtain ⟨_,_,_,ha,hb,hr',he,hs⟩ :=
      binarySpec (i:=k) (j:=k+1) (k:=k) o hz hu (by omega) hj (by omega) hl hU h1 h2
        (hv x) (precRoom hz.large (by omega))
    exact ⟨_,_,_,ha,hb,hr',he,(st.chain su (by omega)).chain
      (Keeps.single (by omega) hs) le_rfl⟩

theorem expression (W : World α) (e : Formula {f : α → ℤ // W.Reads f})
    (h : ∀ x, e.valid (W.env x)) : W.Reads (fun x ↦ e.eval (W.env x)) := by
  induction e with
  | input i => exact i.property
  | nat n => exact W.readNat n
  | pair o l r il ir =>
    exact (il (fun x ↦ (h x).1)).pair (ir (fun x ↦ (h x).2.1)) o (fun x ↦ (h x).2.2)

theorem realize (h : Calc.Z W.env f) : W.Reads f := by
  obtain ⟨e,he⟩ := h
  exact (W.expression e (fun x ↦ (he x).1)).eq (fun x ↦ (he x).2)
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
