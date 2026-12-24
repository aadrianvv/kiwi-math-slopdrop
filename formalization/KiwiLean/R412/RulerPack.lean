import KiwiLean.R412.RulerWitness
import KiwiLean.R412.RulerMatrix

/-!
# R412: the bounded geometric completion of a ruler matrix

At prescribed distance and signed coordinates the remaining
variables are fixed to actual support oscillations. This works
for any placement of columns into the ambient LP.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

variable {X I : Type*} {m n L : ℕ} {D : ℝ} {M : Family I X}

namespace Ruler

def values (M : Family I X) (f : X → X → ℝ) (v : Fin (n+1) → X → ℝ) :
    RulerIndex X I n → ℝ
  | .inl (x,y) => f x y
  | .inr (j,.inl x) => v j x
  | .inr (j,.inr i) => oscillation (M.points i) (v j)

namespace Legal

variable {R : Ruler X n D} {f : X → X → ℝ} {v : Fin (n+1) → X → ℝ} {s K : ℚ}
  (h : R.Legal M f v (s:ℝ) (K:ℝ))

include h

theorem unit (j : Fin (n+1)) (x : X) : |v j x| ≤ 1 :=
  ((h.scalar j).bound x).trans (h.dist.cap _ _)

theorem bounded (p : RulerIndex X I n) : |values M f v p| ≤ 2 := by
  rcases p with ⟨x,y⟩|⟨j,x|i⟩
  · rw [values,abs_of_nonneg (h.dist.metric.nn x y)]
    exact (h.dist.cap _ _).trans (by norm_num)
  · exact (h.unit j x).trans (by norm_num)
  · have hh := Swing.exact_width (h.unit j) (M.points i)
    rw [values,abs_of_nonneg hh.1]
    exact hh.2

theorem fill (hu : Uniform M L) {J : RulerIndex X I n → Fin m} {w : Fin m → ℝ}
    (hw : ∀ i, w (J i) = values M f v i) : (R.equations J M L s K).Holds w := by
  rw [R.holds_equations J hu]
  have hd : distAt J w = f := funext fun _ => funext fun _ => hw (.inl (_,_))
  have hv : scalarAt J w = v := funext fun _ => funext fun _ => hw (.inr (_,.inl _))
  rw [hd,hv]
  refine ⟨h,fun j => ?_⟩
  simp only [osc,hw,values]
  exact Swing.canonical (h.unit j) (h.pay j)

end Legal
end Ruler

def rulerSize (x i n : ℕ) := x*x+(n+1)*(x+i)

def rulerRows (x i n : ℕ) :=
  let d := (x*x+x*x)+(x+(x*x+x*(x*x)))
  let o := d+(x*x+(x*x+(x*(x*x)+x*(x*x))))
  let g := (i+i)+(i*(x*x)+1)
  let s := x+(x+(x+(x+(x*x+(x*x+x*x)))))
  o+(n+1)*(s+g)

theorem ruler_size [Fintype X] [Fintype I] :
    Fintype.card (RulerIndex X I n) = rulerSize (Fintype.card X) (Fintype.card I) n := by
  simp [RulerIndex,rulerSize,Fintype.card_sum,Fintype.card_prod]

theorem ruler_rows [Fintype X] [Fintype I] :
    Fintype.card (RulerRows X I n) = rulerRows (Fintype.card X) (Fintype.card I) n := by
  simp [RulerRows,Tests.OrderIndex,Tests.MetricIndex,Tests.ScalarIndex,Tests.GaugeRows,rulerRows,
    Fintype.card_sum,Fintype.card_prod]

end KiwiLean.R412.Adaptive
