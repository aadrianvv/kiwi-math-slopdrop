import KiwiLean.S0003.PoincareVarianceRead
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
/-! Transmit a genuine chartwise L² estimate through overlaps of
positive volume. The bound is uniform over the function being tested.
No control on any point evaluation is assumed in dimension d ≥ 3. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set SimpleGraph
variable {X:Type*} [MeasurableSpace X]

theorem integrable_deviation (ν:Measure X) [IsFiniteMeasure ν] (F:X→ℝ) (i:Integrable F ν)
    (i2:Integrable (fun x=>(F x)^2) ν) (a:ℝ):Integrable (fun x=>(F x-a)^2) ν:=by
  have eq:(fun x=>(F x-a)^2)=fun x=>(F x)^2+(-2*a)*F x+a^2:=by funext x;ring
  rw [eq]
  exact (i2.add (i.const_mul (-2*a))).add (integrable_const _)

theorem overlap_chart_shift (ν:Measure X) [IsFiniteMeasure ν] (F:X→ℝ) (i:Integrable F ν)
    (i2:Integrable (fun x=>(F x)^2) ν) (U V:Set X) (a b:ℝ) :
    ν.real (U∩V)*(a-b)^2 ≤ 2*((∫x in U,(F x-a)^2 ∂ν)+(∫x in V,(F x-b)^2 ∂ν)) :=by
  have I:=integrable_deviation ν F i i2 a
  have J:=integrable_deviation ν F i i2 b
  let A:=fun x=>(F x-a)^2
  let B:=fun x=>(F x-b)^2
  let C:=U∩V
  have ai:IntegrableOn A C ν:=I.integrableOn
  have bi:IntegrableOn B C ν:=J.integrableOn
  have p (x:X):(a-b)^2≤2*(A x+B x):=by
    dsimp only [A,B];nlinarith only [sq_nonneg (2*F x-a-b)]
  have q:=integral_mono (integrable_const (μ:=ν.restrict C) ((a-b)^2)) ((ai.add bi).const_mul 2) p
  change (∫_ in C,(a-b)^2 ∂ν)≤(∫x in C,2*(A x+B x) ∂ν) at q
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add ai bi] at q
  have ua:(∫x in C,A x ∂ν)≤∫x in U,A x ∂ν:=setIntegral_mono_set I.integrableOn
    (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) (Filter.Eventually.of_forall inter_subset_left)
  have vb:(∫x in C,B x ∂ν)≤∫x in V,B x ∂ν:=setIntegral_mono_set J.integrableOn
    (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) (Filter.Eventually.of_forall inter_subset_right)
  exact q.trans (mul_le_mul_of_nonneg_left (add_le_add ua vb) zero_le_two)

theorem connected_chart_shift {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (c:ι→ℝ) {v:ℝ} (v0:0≤v)
    (edge:∀i j,G.Adj i j→(c i-c j)^2≤v) {i j:ι} (path:G.Reachable i j):
    (c i-c j)^2≤(Fintype.card ι:ℝ)^2*v:=by
  have one (u w:ι) (a:G.Adj u w):dist (c u) (c w)≤Real.sqrt v :=by
    apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [Real.dist_eq,sq_abs,Real.sq_sqrt v0]
    exact edge u w a
  have walk {u w:ι} (p:G.Walk u w):dist (c u) (c w)≤(p.length:ℝ)*Real.sqrt v:=by
    induction p with
    | nil=>simp
    | @cons u w z a _ ih =>
      refine (dist_triangle (c u) (c w) (c z)).trans ((add_le_add (one u w a) ih).trans_eq ?_)
      rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  obtain ⟨p,hp⟩:=path.exists_isPath
  have len: (p.length:ℝ)≤(Fintype.card ι:ℝ):=by exact_mod_cast hp.length_lt.le
  have d:=(walk p).trans (mul_le_mul_of_nonneg_right len (Real.sqrt_nonneg _))
  have s:=(sq_le_sq₀ dist_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).mpr d
  simpa only [Real.dist_eq,sq_abs,mul_pow,Real.sq_sqrt v0] using s

#print axioms overlap_chart_shift
#print axioms connected_chart_shift
end KiwiLean.S0003
