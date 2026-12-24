import KiwiLean.S0005.Mode

/-! S0005. The moment identities needed from the Brownian law.
Each identity has the degree of the time scaling on its left.
The last identity retains only the four pairings crossing from
one residual to the other. -/

noncomputable section
namespace KiwiLean.S0005
open MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Mode
def unit : Mode := ⟨0,0⟩
@[simp] theorem unit_H (z : ℂ) : unit.H z = 1 := by simp [unit,H,harmonic]
end Mode

namespace Observations
variable (o : Observations Ω) (μ : Measure Ω)

def mean (a : Mode) := ∫ ω, o.A a ω ∂μ
def first (a i : Mode) := ∫ ω, o.A a ω * o.M i ω ∂μ
def second (a i j : Mode) := ∫ ω, o.A a ω * o.M i ω * o.M j ω ∂μ
def pair (i j k l : Mode) := ∫ ω, o.residual i j ω * o.residual k l ω ∂μ
def linkTerm (i j k l : Mode) := (i.link k : ℂ) * o.second μ (i.join k) j l

end Observations

structure Regular (μ : Measure Ω) (o : Observations Ω) : Prop where
  nonzero : ∀ᵐ ω ∂μ, o.Z ω ≠ 0
  conjugate : ∀ i, ∀ᵐ ω ∂μ, o.U i.bar ω = star (o.U i ω)
  terminal : ∀ i, MemLp (o.A i) 4 μ
  occupation : ∀ i, MemLp (o.U i) 4 μ

structure DynkinMoments (μ : Measure Ω) (o : Observations Ω) : Prop extends Regular μ o where
  base : ∀ i j : Mode,
    (i.p + j.p + 2 : ℂ) * o.second μ Mode.unit i j =
      i.link j * o.mean μ (i.join j)
  two : ∀ a i j : Mode,
    (a.p + i.p + j.p + 3 : ℂ) * o.second μ a.up i j =
      a.lap * o.second μ a i j +
      a.mixed i * o.first μ (a.join i) j +
      a.mixed j * o.first μ (a.join j) i +
      i.link j * o.mean μ (a.up.plus (i.join j))
  four : ∀ i j k l : Mode,
    (i.p + j.p + k.p + l.p + 4 : ℂ) * o.pair μ i j k l =
      o.linkTerm μ i j k l + o.linkTerm μ i j l k +
      o.linkTerm μ j i k l + o.linkTerm μ j i l k

variable {μ : Measure Ω} {o : Observations Ω}

namespace Regular

theorem M_bar (h : Regular μ o) (i : Mode) :
    ∀ᵐ ω ∂μ, o.M i.bar ω = star (o.M i ω) := by
  filter_upwards [h.conjugate i] with ω eq
  simp only [Observations.M,←Mode.bar_up,o.A_bar,Mode.lap_bar,Mode.scale_bar,eq,
    Complex.star_def,map_div₀,map_sub,map_mul,Complex.conj_ofReal]

theorem residual_bar (h : Regular μ o) (i j : Mode) :
    ∀ᵐ ω ∂μ, o.residual i.bar j.bar ω = star (o.residual i j ω) := by
  filter_upwards [h.M_bar i,h.M_bar j,h.conjugate (i.join j)] with ω a b c
  simp only [Observations.residual,a,b,Mode.link_bar,Mode.join_bar,c,
    Complex.star_def,map_sub,map_mul,Complex.conj_ofReal]

theorem M_mem (h : Regular μ o) (i : Mode) : MemLp (o.M i) 4 μ := by
  unfold Observations.M
  simp only [div_eq_mul_inv]
  exact ((h.terminal i.up).sub ((h.occupation i).const_mul (i.lap : ℂ))).mul_const (i.scale : ℂ)⁻¹

theorem product_mem (h : Regular μ o) (i j : Mode) :
    MemLp (fun ω => o.M i ω * o.M j ω) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  exact (h.M_mem i).mul (h.M_mem j)

variable [IsProbabilityMeasure μ]

theorem residual_mem (h : Regular μ o) (i j : Mode) : MemLp (o.residual i j) 2 μ :=
  (h.product_mem i j).sub (((h.occupation (i.join j)).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).const_mul
    (i.link j : ℂ))

theorem second_int (h : Regular μ o) (a i j : Mode) :
    Integrable (fun ω => o.A a ω * o.M i ω * o.M j ω) μ := by
  simp_rw [mul_assoc]
  exact ((h.terminal a).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_mul
    (h.product_mem i j)

end Regular

#print axioms Regular.second_int
end KiwiLean.S0005
