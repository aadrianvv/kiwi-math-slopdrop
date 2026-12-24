import KiwiLean.R033.SmallEndBits
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Prod
/-! An actual small-end anti-concentration estimate for the Rademacher
Kac ensemble. The even coefficients are independent fair sign choices
(all 2^(2m) patterns have the same weight). All remaining terms can form
an independent, arbitrarily distributed random background. No density,
Gaussian approximation or positive probability of an equality is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal
def evenBits (m:ℕ):Measure (Finset (Fin (2*m))):=uniformOn Set.univ
instance (m:ℕ):IsProbabilityMeasure (evenBits m):=by unfold evenBits;infer_instance
theorem evenBits_mass (m:ℕ) (s:Finset (Finset (Fin (2*m)))):
    (evenBits m).real (s:Set (Finset (Fin (2*m))))=(s.card:ℝ)/(2:ℝ)^(2*m):=by
  simp [evenBits,measureReal_def,uniformOn_univ,Measure.count_apply_finset]

/-- The selected sites are precisely 0,2,...,4m-2. -/
def evenSignPoly (m:ℕ) (a:ℝ→ℝ) (s:Finset (Fin (2*m))) (x:ℝ):ℝ:=
  a x+∑i:Fin (2*m),(if i∈s then (1:ℝ) else -1)*x^(2*i.val)
def signNear (m:ℕ) (a:ℝ→ℝ) (I:Set ℝ) (δ:ℝ):Set (Finset (Fin (2*m))):=
  {s | (∀x∈I,-δ≤evenSignPoly m a s x) ∧ ∃x∈I,evenSignPoly m a s x≤δ}
theorem evenSignPoly_eq (m:ℕ) (a:ℝ→ℝ) (s:Finset (Fin (2*m))) (x:ℝ):
    evenSignPoly m a s x=bitValue (fun y=>a y-∑i:Fin (2*m),y^(2*i.val))
      (fun i:Fin (2*m)=>fun y=>2*y^(2*i.val)) s x:=by
  classical
  have E(i:Fin (2*m)):(if i∈s then (1:ℝ) else -1)*x^(2*i.val)=
      -(x^(2*i.val))+(if i∈s then 2*x^(2*i.val) else 0):=by split_ifs <;> ring
  simp only [evenSignPoly,bitValue,E,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [←Finset.sum_filter]
  simp
  ring
theorem actual_rademacher_small_end (m:ℕ) (a:ℝ→ℝ) (I:Set ℝ) {d δ:ℝ} (hd:0≤d) (d1:d≤1)
    (sep:∀x∈I,d≤|x|) (ep:0≤δ) (gap:δ<d^(4*m)):
    (evenBits m).real (signNear m a I δ) ≤ 1/√((m:ℝ)+1) :=by
  let base:=fun y=>a y-∑i:Fin (2*m),y^(2*i.val)
  let inc:=fun i:Fin (2*m)=>fun y:ℝ=>2*y^(2*i.val)
  have A:signNear m a I δ=(nearMin base inc I δ:Set (Finset (Fin (2*m)))):=by
    ext s
    simp only [signNear,Set.mem_ofPred,Finset.mem_coe,nearMin,Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [evenSignPoly_eq,base,inc]
  rw [A,evenBits_mass]
  apply nearMin_uniform_bound m base inc I ep
  intro i x hx
  have deg:2*i.val≤4*m:=by omega
  have lo:d^(4*m)≤|x|^(2*i.val):=(pow_le_pow_of_le_one hd d1 deg).trans (pow_le_pow_left₀ hd (sep x hx) _)
  have xx:0≤x^(2*i.val):=by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _
  rw [pow_abs,abs_of_nonneg xx] at lo
  change 2*δ<2*x^(2*i.val)
  linarith only [gap,lo]

theorem random_background_small_end {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (m:ℕ) (A:Ω→ℝ→ℝ) (I:Set ℝ) {d δ:ℝ} (hd:0≤d) (d1:d≤1) (sep:∀x∈I,d≤|x|) (ep:0≤δ) (gap:δ<d^(4*m))
    (me:MeasurableSet {z:Ω×Finset (Fin (2*m))|z.2∈signNear m (A z.1) I δ}):
    (μ.prod (evenBits m)).real {z:Ω×Finset (Fin (2*m))|z.2∈signNear m (A z.1) I δ} ≤ 1/√((m:ℝ)+1) :=by
  let H: Set (Ω×Finset (Fin (2*m))) := {z|z.2∈signNear m (A z.1) I δ}
  let q:ℝ:=1/√((m:ℝ)+1)
  have qp:0≤q:=by dsimp [q];positivity
  have point (w:Ω):(evenBits m) (Prod.mk w ⁻¹' H)≤ENNReal.ofReal q:=by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal qp]
    exact actual_rademacher_small_end m (A w) I hd d1 sep ep gap
  have bound:(μ.prod (evenBits m)) H≤ENNReal.ofReal q:=by
    rw [Measure.prod_apply me]
    exact (lintegral_mono point).trans_eq (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal qp)
#print axioms actual_rademacher_small_end
#print axioms random_background_small_end
end KiwiLean.R033
