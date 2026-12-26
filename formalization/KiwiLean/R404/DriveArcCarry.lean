import KiwiLean.R404.DriveArcMark

/-! Accumulate the second boundary mark through an arbitrary
number of tile reveals in a single Cardy round. Only the starting
clearance matters, since the total time is bounded by the exit rule. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

variable {V₀ V₁ V₂ : Set Site} {D₀ : Pointed V₀} {D₁ : Pointed V₁} {D₂ : Pointed V₂}
    (A : Mark D₀) (B : Mark D₁) (C : Mark D₂)

def Carries (ω : Config) (u w t : ℝ) :=
  40*u ≤ A.width →
    B.body ω = A.body ω ∧ Transport u A.angle (B.angle-w) t

def One (ω : Config) (u v t : ℝ) :=
  2*u ≤ B.width → C.body ω = B.body ω ∧
    ∀ w : ℝ, |w| ≤ u → AngleStep u (B.angle-w) (C.angle-(w+v)) t

theorem start (ω : Config) (u : ℝ) : Carries A A ω u 0 0 := by
  intro _
  rw [sub_zero]
  exact ⟨rfl,.start⟩

variable {A B C} {ω : Config} {u w t v s : ℝ}

theorem Carries.next (old : Carries A B ω u w t) (step : One B C ω u v s)
    (up : 0 < u) (tiny : u ≤ 1/100) (tip : |w| ≤ u) (time : t ≤ u^2) :
    Carries A C ω u (w+v) (t+s) := by
  intro wide
  obtain ⟨same,path⟩ := old wide
  have move := path.motion up tiny (by linarith only [time,sq_nonneg u]) A.range.1
    (by rw [Mark.angle,sub_sub_cancel];linarith)
  have room : 2*u ≤ B.width := by
    unfold Mark.angle at move
    linarith only [(abs_le.mp move).2,(abs_le.mp tip).2,wide,up]
  obtain ⟨eq,advance⟩ := step room
  exact ⟨eq.trans same,path.next (advance w tip)⟩

theorem Carries.jump (old : Carries A B ω u w t) (up : 0 < u) (tiny : u ≤ 1/100)
    (tip : |w| ≤ 2*u) (time : t ≤ 2*u^2) (wide : 40*u ≤ A.width) :
    |B.angle-A.angle| ≤ 36*u := by
  have move := (old wide).2.motion up tiny time A.range.1
    (by rw [Mark.angle,sub_sub_cancel];linarith)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp move).1,(abs_le.mp move).2,
    (abs_le.mp tip).1,(abs_le.mp tip).2]

#print axioms Carries.next
#print axioms Carries.jump

end Shadow

end
end KiwiLean.R404.Triangular.Drive
