import FastSignedDiv
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ} {x y : ℤ}

def projectRound : Block :=
  .op .add 0 0 0 ▷ .op .add 0 0 1 ▷ .op .add 1 1 1 ▷ signedDiv

def Performs (N w R : ℕ) (x y : ℤ) :=
  Fits (program projectRound) N w N ∧
  ∀ (s : Bank w) (mem : ℕ → Word w), s 0 = (x:Word w) → s 1 = (y:Word w) →
    s 4 = (R:Word w) → s 5 = ((w-1:ℕ):Word w) →
    ∃ t j c, Runs (program projectRound) N (⟨0,s,mem⟩ : State w)
      ⟨projectRound.len,t,mem⟩ j c ∧ j ≤ 12*(R+1)+17 ∧ c ≤ 6*w*(12*(R+1)+17) ∧
      decode (t 2) = Fixed.nearest x y

theorem projectRuns (hN : 2^32 ≤ N) (hn : N < 2^w) (h : Width.RoundRaw R x y)
    (hw : 2*R+2 ≤ w) : Performs N w R x y := by
  constructor
  · refine ⟨le_rfl,hn,hn.le,?_,?_⟩
    · have h : (program projectRound).length ≤ 64 := by decide
      omega
    · intro r j h
      rw [program,List.mem_append] at h
      rw [program,List.length_append,emitLen,List.length_singleton]
      rcases h with h | h
      · have := legal _ _ h; omega
      · simp at h
  · intro s mem h0 h1 h4 h5
    let a := gate s .add 0 0 0
    let b := gate a .add 0 0 1
    let c := gate b .add 1 1 1
    have hc : c 0 = ((2*x+y:ℤ):Word w) := by
      change alu .add (alu .add (s 0) (s 0)) (s 1) = _
      rw [addEq,addEq,h0,h1,two_mul,Int.cast_add,Int.cast_add]
    have hd : c 1 = ((2*y:ℤ):Word w) := by
      change alu .add (s 1) (s 1) = _
      rw [addEq,h1,two_mul,Int.cast_add]
    obtain ⟨t,⟨k,hk,hb⟩,he⟩ := signedDivSpec h.num h.den (by have := h.positive; omega)
      hw (mem 0) c hc hd h4 h5
    have hu : Does (mem 0) projectRound s t (1+(1+(1+k))) :=
      .seq (.op s .add 0 0 0) (.seq (.op a .add 0 0 1) (.seq (.op b .add 1 1 1) hb))
    obtain ⟨cost,hr⟩ := hu.runs (show 0 < N by omega)
    refine ⟨t,_,cost,hr,by omega,(runBound (by omega) hr).trans
      (Nat.mul_le_mul_left _ (by omega)),?_⟩
    rw [he]
    exact decoded h.output (by omega)

