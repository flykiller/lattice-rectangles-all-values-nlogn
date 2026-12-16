import FastCalcPack

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open RegularCount
namespace Pack
variable {N s l r : α → ℕ} {addr : ι → ℕ} {i D W a c m n : ℕ}
variable {t : Bank W} {M : Mem W} {u : Fragment} {P : Mem W → Prop}
variable {p : Pack E N s l r addr i D}

def Checked (p : Pack E N s l r addr i D) (a c n : ℕ) :=
  p.scale ≤ c ∧ p.start ≤ n ∧ Fragment.Room p.stages n (a*precision n) a c

def Done (p : Pack E N s l r addr i D) (a c m n : ℕ) (u : Fragment)
    (t : Bank W) (M : Mem W) (P : Mem W → Prop) :=
  Fits (u.code a c).program n W m ∧
  ∃ (st : State W) (k b : ℕ), Runs (u.code a c).program m (⟨0,t,M⟩ : State W) st k b ∧
    k ≤ p.ticks a c ∧ b ≤ 6*W*k ∧ Ready m n st.reg st.mem ∧ P st.mem

theorem done (hu : u ∈ p.stages) (g : Fragment.Room p.stages n W a c) (h : Ready m n t M)
    (ht : u.Works a c m n t M P) : p.Done a c m n u t M P := by
  obtain ⟨hf,st,k,b,hr,hk,hb,hs,hp⟩ := g.finish hu h ht
  exact ⟨hf,st,k,b,hr,hk.trans (Nat.succ_le_succ (Fragment.part hu a c)),hb,hs,hp⟩

theorem index (hu : u ∈ IndexSet.stages) (g : Fragment.Room p.stages n W a c)
    (h : Ready m n t M) (ht : u.Works a c m n t M P) : p.Done a c m n u t M P :=
  done (p.indexIn hu) g h ht

theorem prepareStep {f : α → ℕ} (p : Pack E N s l r addr i D) (hf : f ∈ caps N) :
    ∃ u ∈ p.prepare, ∀ n a c, p.Checked a c n →
      ∀ m (t : Bank (a*precision n)) (M : Mem (a*precision n)), Ready m n t M →
        ∀ x, Cells.Inputs addr (E x) i M → (∀ j, Width.Small (D*precision n) (E x j)) →
          p.Done a c m n u t M (fun T ↦ (T 14).val = Digits.extra (f x) ∧ (T 15).val = 2^Digits.extra (f x) ∧
            ∀ j, 16 ≤ j → j < i → T j = M j) := by
  obtain ⟨u,hu,he⟩ := p.extra f hf
  refine ⟨u,hu,?_⟩
  rintro n a c ⟨hc,hn,g⟩ m t M ht x hi hb
  exact done (p.prepIn hu) g ht (he a c m n _ hn hc g.size t M ht x hi hb)

theorem queryStep {x : α} (g : p.Checked a c (N x))
    {t : Bank (a*precision (N x))} {M : Mem (a*precision (N x))}
    (ht : Ready m (N x) t M) (hi : Cells.Inputs addr (E x) i M)
    (hb : ∀ j, Width.Small (D*precision (N x)) (E x j)) :
    p.Done a c m (N x) p.query t M (fun T ↦ written (N x) (s x) (l x) (r x) T ∧
      ∀ j ≥ 20, j < i ∨ p.start ≤ j → T j = M j) :=
  done p.queryIn g.2.2 ht (p.eval a c m _ x g.2.1 g.1 g.2.2.size t M ht hi hb)

theorem parameters (p : Pack E N s l r addr i D) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ IndexSet.Limits c ∧
    ∀ n, p.start ≤ n → p.Checked a c n := by
  obtain ⟨B,hb⟩ := p.common (le_refl p.scale)
  exact ⟨B+1,p.scale,Nat.succ_pos B,IndexSet.positive p.limits,IndexSet.limits p.limits,
    fun _ hn ↦ ⟨le_rfl,hn,hb _ (Nat.le_succ B) _ (p.minSize.trans hn)⟩⟩

end Pack

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
