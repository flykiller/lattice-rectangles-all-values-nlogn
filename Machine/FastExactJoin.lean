import FastExactThird

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

attribute [local irreducible] columns
open RegularCount

theorem address (N i : ℕ) : MainFFT.address N i < MainFFT.len N := by
  rw [MainFFT.addressEq,MainFFT.sizeEq]
  exact mem_range.mp (Spread.wrapMem (Spread.sizePos _) _)

theorem fftOutput (hn : 2^32 ≤ N) (w : Bool) (hi : i < MainFFT.len N) :
    Bounded (tableBits N) (load (pass N w).data i) := by
  apply fromFits (k := tableBits N) _ le_rfl
  apply signedCap ((fftWidth hn w).2 i hi)
  obtain ⟨hl,hh,_⟩ := MainFFT.widthBound N
  unfold tableBits outBits MainFFT.magnitude
  omega

theorem inc {u v : VecZ} (h : Bounded d u) (g : Bounded d v) :
    Bounded (d+1) (u+v) := ⟨h.1.sum g.1,h.2.sum g.2⟩

def result (N i : ℕ) :=
  MainFFT.readOrder N i (pass N false).data (pass N true).data
    (scan N (MainFFT.groups N)).data

theorem mixWidth (hn : 2^32 ≤ N) (hi : 0 < i) (hu : i ≤ N) :
    Bounded (30*precision N+380) (result N i) := by
  have hp := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have h := scanWidth hi hu (k := MainFFT.groups N) (by unfold MainFFT.groups; omega)
  have h1 := fftOutput hn false (address N i)
  have h2 := fftOutput hn true (address N i)
  have hv := scalarNat (hu.trans (Signal.powerSize N))
  have ha : Bounded (precision N) ((i:ℤ),0) := ⟨hv,scalarZero _⟩
  have hb : Bounded (precision N+precision N) (0,(i:ℤ)^2) :=
    ⟨scalarZero _,by change TransferWidth.Scalar _ ((i:ℤ)^2); rw [sq]; exact hv.prod hv⟩
  have ht := inc (h1.up (show tableBits N ≤ precision N+tableBits N+1 by omega)) (ha.times h2)
  have hz := inc ht ((hb.times h).up (by unfold tableBits; omega))
  exact hz.up (by unfold tableBits; omega)

theorem combined (hn : 2^32 ≤ N) (hi : 0 < i) (hu : i ≤ N) :
    Bounded (30*precision N+380) (load (data N).main i) := by
  have he : load (data N).main i =
      ZTransform.shrink (2^(MainFFT.bits N-workBits N)) (result N i) := by
    change load (MainFFT.evaluate N N (columns N).poles).data i = _
    simp only [MainFFT.evaluate,loadFn _ (show i < N+1 by omega),ite_eq_right hi.ne']
    rfl
  rw [he]
  exact shrinkWithin (mixWidth hn hi hu) (by positivity)

end Rectangles.Analysis.Digits.Fast.Exact
