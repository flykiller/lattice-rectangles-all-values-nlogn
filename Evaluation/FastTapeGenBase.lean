import FastTapeTotal
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

structure Env (X : Type) where
  P : X → ℕ
  pos : ∀ x, 0 < P x
  slots : ℕ
  input : X → ℕ → ℕ

variable {X : Type} {E : Env X} {f g : X → ℕ} {d e : ℕ}

def Low (M L : Mem w) (a : ℕ) := ∀ j, j < a → L j = M j
def Given (E : Env X) (x : X) (M : Mem w) :=
  ∀ j < E.slots, M j = (E.input x j : Word w)

theorem Low.trans {M L D : Mem w} (h : Low M L a) (g : Low L D a) : Low M D a :=
  fun j hj => (g j hj).trans (h j hj)
theorem Low.down {M L : Mem w} (h : Low M L a) (hb : b ≤ a) : Low M L b :=
  fun j hj => h j (by omega)
theorem Given.transfer {x : X} {M L : Mem w} (h : Given E x M) (g : Low M L a)
    (ha : E.slots ≤ a) : Given E x L := fun j hj => (g j (by omega)).trans (h j hj)

def Linear (E : Env X) (f : X → ℕ) := ∃ c : ℕ, ∀ x, f x ≤ c*E.P x
def Size (E : Env X) (f : X → ℕ) := ∃ c : ℕ, ∀ x, Tensor.Cap (f x) (c*E.P x)
theorem Linear.size (h : Linear E f) : Size E f := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x => (hc x).trans Nat.lt_two_pow_self.le⟩
theorem Linear.cst (E : Env X) (a : ℕ) : Linear E (fun _ => a) :=
  ⟨a,fun x => Nat.le_mul_of_pos_right _ (E.pos x)⟩
theorem Linear.plus (h : Linear E f) (g' : Linear E g) : Linear E (fun x => f x+g x) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := g'
  exact ⟨c+b,fun x => (Nat.add_le_add (hc x) (hb x)).trans_eq (add_mul _ _ _).symm⟩
theorem Size.log (h : Size E f) : Linear E (fun x => Nat.clog 2 (f x)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x => Width.clogCap (hc x)⟩
theorem Size.small (h : Size E f) :
    ∃ c : ℕ, ∀ x w, c*E.P x ≤ w → f x < 2^w := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c+1,fun x w hw => ?_⟩
  rw [add_mul,one_mul] at hw
  have := E.pos x
  exact lt_of_le_of_lt (hc x) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
theorem Size.plus (h : Size E f) (g' : Size E g) : Size E (fun x => f x+g x) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := g'
  refine ⟨c+b+1,fun x => ((hc x).plus (hb x)).enlarge ?_⟩
  rw [add_mul,add_mul,one_mul]
  have := E.pos x
  omega
theorem Size.times (h : Size E f) (g' : Size E g) : Size E (fun x => f x*g x) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := g'
  refine ⟨c+b,fun x => ?_⟩
  rw [add_mul]; exact (hc x).times (hb x)

def Builds (E : Env X) (f : X → ℕ) :=
  ∀ d ≥ E.slots, ∃ (u : Part) (c : ℕ), ∀ (x : X) {w : ℕ}, 1800 ≤ w → c*E.P x ≤ w →
    ∀ (s : Bank w) (M : Mem w), Given E x M →
    ∃ t L, Run u s M t L ∧ Low M L d ∧ t 4 = (f x:Word w)

structure Calc (E : Env X) (f : X → ℕ) : Prop where
  size : Size E f
  build : Builds E f

theorem slot (j : ℕ) (hj : j < E.slots) (h : Size E (fun x => E.input x j)) :
    Calc E (fun x => E.input x j) := by
  refine ⟨h,fun _ _ => ⟨.get j 4,0,?_⟩⟩
  intro x w _ _ s M hm
  exact ⟨_,_,.get ..,fun _ _ => rfl,hm _ hj⟩

theorem const (E : Env X) (i : ℕ) : Calc E (fun _ => i) := by
  refine ⟨(Linear.cst E i).size,fun _ _ => ⟨.cpu (addr i ▷ .op .bor 4 2 2),i,?_⟩⟩
  intro x w hw he s M _
  have := quotaLo hw
  have hi := Nat.le_mul_of_pos_right i (E.pos x)
  refine ⟨gate (point s i) .bor 4 2 2,M,.cpu (((addrSpec s (M 0) i).bound.seq
    (Does.op (point s i) .bor 4 2 2).bound).up (by omega)),fun _ _ => rfl,?_⟩
  exact copyEq (i:Word w)

