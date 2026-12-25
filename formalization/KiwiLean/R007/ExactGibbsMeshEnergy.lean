import KiwiLean.R007.ExactMacroMeshEnergy
import KiwiLean.R007.ExactJointLateReserve
import Mathlib.Probability.Moments.Variance
/-! Genuine ordinary and simultaneous-exact-size all-grid estimates for
a macroscopic partition wing. Prefix-square energy replaces a conditional
functional CLT by finite-dimensional tests with an explicit, uniform
mesh-removal budget. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Finset Filter Real Set
open scoped ENNReal ProbabilityTheory

theorem independent_wing_energy {w:ℕ}(p:Fin w→unitInterval)(hp:∀i,p i≠0)(a:Fin w→ℝ):
    let W:=blockLaw p
    let V:=fun z:Fin w→ℕ=>∑i,a i*centeredGeo (p i) (z i)
    Integrable (fun z=>V z^2) W ∧ (∫z,V z^2 ∂W)=∑i,(a i)^2*geoVar (p i):=by
  intro W V
  let G:=fun i:Fin w=>geometricMeasure (p i)
  let f:=fun (i:Fin w)(z:ℕ)=>a i*centeredGeo (p i) z
  have E(i:Fin w):MeasurePreserving (Function.eval i) W (G i):=measurePreserving_eval G i
  have S(i:Fin w):MemLp (centeredGeo (p i)) 2 (G i):=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr (centeredGeo_square_integ (p i) (hp i))
  have Si(i:Fin w):MemLp (f i) 2 (G i):=(S i).const_mul _
  have P:MemLp V 2 W:=memLp_finsetSum univ fun i _=>(Si i).comp_measurePreserving (E i)
  have VE:V=∑i:Fin w,fun z:Fin w→ℕ=>f i (z i):=by funext z;simp [V,f]
  have zero:(∫z,V z ∂W)=0:=by
    change (∫z,∑i,f i (z i) ∂W)=0
    rw [integral_finsetSum univ (fun i _=>show Integrable (fun z:Fin w→ℕ=>f i (z i)) W from ((Si i).comp_measurePreserving (E i)).integrable (by norm_num))]
    apply sum_eq_zero;intro i _
    have X:(∫z,f i (z i) ∂W)=(∫x,f i x ∂G i):=by
      rw [←(E i).map_eq,integral_map (E i).measurable.aemeasurable (measurable_of_countable (f i)).aestronglyMeasurable]
    rw [X]
    change (∫x,a i*centeredGeo (p i) x ∂G i)=0
    rw [integral_const_mul,centeredGeo_zero _ (hp i),mul_zero]
  refine ⟨P.integrable_sq,?_⟩
  rw [←variance_of_integral_eq_zero P.aemeasurable zero,VE]
  change variance (∑i:Fin w,fun z:Fin w→ℕ=>f i (z i)) (Measure.pi G)=_
  rw [variance_sum_pi (μ:=G) (X:=f) Si]
  apply sum_congr rfl;intro i _
  change variance (fun z=>a i*centeredGeo (p i) z) (G i)=_
  rw [variance_const_mul,variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable (centeredGeo_zero _ (hp i))]
  exact congrArg (fun s:ℝ=>(a i)^2*s) (geom_centered_variance _ (hp i))

def genuineWing {w:ℕ}(q:Tilt)(L:ℕ)(z:Fin w→ℕ)(i:Fin w):ℝ:=
  centeredGeo (geomSuccess q (L+i.val)) (z i)

theorem true_mesh_energy {w:ℕ}(q:Tilt)(L J:ℕ){δ:ℝ}(dp:0<δ)
    (floor:∀i:Fin w,δ≤(geomSuccess q (L+i.val):ℝ)):
    let W:=tailWingLaw q L w
    let G:=@genuineWing w q L
    Integrable (fun z=>slopeBill L J (G z)) W ∧
       (∫z,slopeBill L J (G z) ∂W)≤(J:ℝ)*w/δ^2:=by
  intro W G
  let p:=fun i:Fin w=>geomSuccess q (L+i.val)
  have s (r:ℕ): Integrable (fun z=>(slopeRead L r (G z))^2) W ∧
      (∫z,(slopeRead L r (G z))^2 ∂W)≤(w:ℝ)/δ^2:=by
    let a:=fun i:Fin w=>if r<L+i.val+1 then (1:ℝ) else 0
    obtain ⟨I,R⟩:=independent_wing_energy p (fun i=>geomSuccess_ne_zero q (L+i.val)) a
    have e(z:Fin w→ℕ):slopeRead L r (G z)=∑i,a i*centeredGeo (p i) (z i):=by
      apply sum_congr rfl;intro i _
      dsimp only [a,genuineWing,G,p];split_ifs <;> simp
    simp_rw [e]
    refine ⟨I,R.le.trans ?_⟩
    calc _≤∑_i:Fin w,1/δ^2:=by
           apply sum_le_sum;intro i _
           dsimp only [a];split_ifs
           · simpa only[one_pow,one_mul] using geoVar_upper (p i) dp (floor i)
           · simp only [zero_pow (by decide:2≠0),zero_mul];positivity
         _=_:=by simp;ring
  refine ⟨integrable_finsetSum _ (fun i _=>(s i).1),?_⟩
  change (∫z,∑r∈range J,(slopeRead L r (G z))^2 ∂W)≤_
  rw [integral_finsetSum _ (fun i _=>(s i).1)]
  calc _≤∑_r∈range J,(w:ℝ)/δ^2:=sum_le_sum (fun r _=>(s r).2)
       _=_:=by simp;ring

theorem true_mesh_probability {w:ℕ}(q:Tilt)(L J m:ℕ){δ u:ℝ}(dp:0<δ)(up:0<u)
    (floor:∀i:Fin w,δ≤(geomSuccess q (L+i.val):ℝ)):
    (tailWingLaw q L w).real (meshBad (@genuineWing w q L) L J m u)≤
       (m:ℝ)*((J:ℝ)*w/δ^2)/u^2:=by
  obtain ⟨I,R⟩:=true_mesh_energy q L J dp floor
  exact finite_mesh_price _ _ _ _ _ up I R

#print axioms true_mesh_probability
end KiwiLean.R007.BlockFourier.MacroBridge
