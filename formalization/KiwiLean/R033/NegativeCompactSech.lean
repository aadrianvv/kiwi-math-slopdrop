import KiwiLean.R033.SechUnitPrice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! A true stationary path lies below any fixed negative level on any
given finite interval with a strictly positive, translation-uniform
probability. We retain all countably many tests, including no tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology ProbabilityTheory

theorem negative_compact_grid (L:PathLaw stationary){T C:ℝ}(tp:0≤T)(cp:0≤C):∃p:ℝ,0<p ∧ p≤1 ∧
    ∀{ι:Type}[Fintype ι](u:ℝ)(t:ι→ℝ),(∀i,t i∈Icc u (u+T))→
       p≤Orthant (fun z i=>L.X (t i) z) L.μ (fun _=>-C):=by
  obtain ⟨k,hk⟩:=sech_high_barrier L T
  let M:ℝ:=k
  let H:=L.μ.real (below L.X (Icc 0 T) (fun _=>M))
  let a:ℝ:=(cosh (T/2))⁻¹
  let V:=exp (((M+C)/a)^2)
  have vp:0<V:=exp_pos _
  have ap:0<a:=inv_pos.mpr (cosh_pos _)
  let p:=min (H^2/V) 1
  refine ⟨p,lt_min (div_pos (pow_pos hk 2) vp) zero_lt_one,min_le_right _ _,?_⟩
  intro ι ft u t loc
  classical
  by_cases ne:Nonempty ι
  · let t':=fun i=>t i-u
    have bound(i):t' i∈Icc 0 T:=⟨by dsimp only [t'];linarith only [(loc i).1],by dsimp only [t'];linarith only [(loc i).2]⟩
    let j:=ne.some
    have gram(i):a≤stationary (t' i) (t' j):=by
      apply inv_anti₀ (cosh_pos _);apply cosh_le_cosh.mpr
      rw [abs_of_nonneg (show 0≤T/2 by positivity)]
      exact abs_le.mpr ⟨by linarith only [(bound i).1,(bound j).2],by linarith only [(bound i).2,(bound j).1]⟩
    have P:=orthant_column_cost (L.grid t') j (by simp [stationary]) ap (Nat.cast_nonneg k) cp gram
    rw [←orthant_law (gaussian_grid L.gaussian t').aemeasurable] at P
    have lt:H≤Orthant (fun z i=>L.X (t' i) z) L.μ (fun _=>M):=measureReal_mono (fun _ h i=>h _ (bound i))
    have same(i j):stationary (t' i) (t' j)=stationary (t i) (t j):=by simp [t',stationary]
    have Q:=slepian_barrier (L.grid t') (L.grid t) (fun i=>same i i) (fun i j=>(same i j).le) (fun _=>-C)
    rw [←orthant_law (gaussian_grid L.gaussian t').aemeasurable,←orthant_law (gaussian_grid L.gaussian t).aemeasurable] at Q
    apply (min_le_left _ _).trans
    apply le_trans _ Q
    exact (div_le_iff₀ vp).2 (by rw [mul_comm];exact (pow_le_pow_left₀ hk.le lt 2).trans P)
  · let _ :IsEmpty ι:=not_nonempty_iff.mp ne
    have eq:{z:L.Ω| (fun i:ι=>L.X (t i) z)≤(fun _=>-C)}=univ:=by ext z;simp
    simpa only [Orthant,eq,probReal_univ] using (min_le_right (H^2/V) 1)
theorem negative_compact_countable (L:PathLaw stationary){T C:ℝ}(tp:0≤T)(cp:0≤C):∃p:ℝ,0<p ∧
    ∀{ι:Type}[Countable ι](u:ℝ)(t:ι→ℝ),(∀i,t i∈Icc u (u+T))→
       p≤L.μ.real {z|∀i,L.X (t i) z≤-C}:=by
  obtain ⟨p,pp,_,P⟩:=negative_compact_grid L tp cp
  refine ⟨p,pp,?_⟩
  intro ι ci u t loc
  have mX(i:ι):Measurable (L.X (t i)):=L.meas _
  apply ge_of_tendsto (finite_test_limit (μ:=L.μ) mX (fun _=>-C))
  exact Eventually.of_forall (fun (S:Finset ι)=>P u (fun i:S=>t i) (fun i=>loc i))
#print axioms negative_compact_countable
end KiwiLean.R033
