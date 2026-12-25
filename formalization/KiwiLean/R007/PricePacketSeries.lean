import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-! Remove all exceptional sampled packets after paying their *relative*
conditional L² cost. Packets may overlap and can share auxiliary randomness;
no conditional independence is imposed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Finset

theorem packet_exception_geometric {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] {A:Set Ω} (bad:ℕ→Set Ω) {Z C L q:ℝ}
    (z:0≤Z)(c:0≤C)(l:0≤L)(h:0≤q)(hq:q<1)(k n:ℕ)
    (price:∀j∈Finset.Ico k n, μ.real (bad j ∩ A)≤Z*C*Real.sqrt (μ.real (bad j)))
    (base:∀j∈Finset.Ico k n,μ.real (bad j)≤(L*q^j)^2):
    μ.real ((⋃j∈Finset.Ico k n,bad j)∩A) ≤ Z*C*L*q^k/(1-q):=by
  classical
  have swap:((⋃j∈Finset.Ico k n,bad j)∩A)=⋃j∈Finset.Ico k n,(bad j∩A):=by
    ext x; simp only [Set.mem_inter_iff,Set.mem_iUnion]; aesop
  rw [swap]
  calc
    _ ≤ ∑ j∈Finset.Ico k n, μ.real (bad j∩A):=measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j∈Finset.Ico k n, (Z*C*L)*q^j:=by
      refine Finset.sum_le_sum (fun j hj=>(price j hj).trans ?_)
      have H:Real.sqrt (μ.real (bad j))≤L*q^j:=by
        calc
          _ ≤ Real.sqrt ((L*q^j)^2):=Real.sqrt_le_sqrt (base j hj)
          _ = L*q^j:=Real.sqrt_sq (mul_nonneg l (pow_nonneg h j))
      exact (mul_le_mul_of_nonneg_left H (mul_nonneg z c)).trans_eq (by ring)
    _ = (Z*C*L)*∑j∈Finset.Ico k n,q^j:=(Finset.mul_sum ..).symm
    _ ≤ Z*C*L*(q^k/(1-q)):=mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one h hq) (by positivity)
    _ = _:=by ring
#print axioms packet_exception_geometric
end KiwiLean.R007.Gaussian
