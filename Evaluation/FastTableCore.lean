import SharedRange
import FastReaderTypes

namespace Rectangles.Analysis.Line
variable {n i : ℕ}

def axisStore {A : Type} (r : ℕ) (f : ℤ → A) :=
  Array.ofFn fun i : Fin (2*r+1) => f ((i.val:ℤ)-r)

theorem tabGet {A : Type} (f : Fin n → A) (a : A) (h : i < n) :
    (Array.ofFn f).getD i a = f ⟨i,h⟩ := by
  simp [Array.getD_eq_getD_getElem?,h]

def both {A : Type} (f : Bool → A) := (f false,f true)

namespace Build
variable {α : Type}

def writePlane (N M : ℕ) (f : VecZ → α) : Plane α :=
  axisStore (wideRealZ * rad N^2 * fineZ N) fun x =>
  axisStore (wideZ M * (precision N+1) * fineZ N) fun y => f (x,y)

def writeKeys (N M : ℕ) (f : Key → α) : Family α :=
  writePlane N M fun x => writePlane N M fun y => f (x,y)

end Build
end Rectangles.Analysis.Line
