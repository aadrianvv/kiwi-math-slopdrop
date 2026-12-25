import KiwiLean.R007.ExactGibbsMeshEnergy
import KiwiLean.R007.EarlyWingCoupling
/-! An actual relative oscillation bound all the way through two integer
area pins: the mesh cost is O(η/ε²) times the two consecutive original
lattice prices, uniformly in both early arrays, their rank differences,
the demanded size, and the rest of the comparison test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal

theorem macro_success_floor {M:ℝ}(mp:0<M){a:ℝ}{L:ℕ}(cut:a*M≤(L:ℝ)+1)(j:ℕ):
    1-exp (-a)≤(geomSuccess (boltzTilt M mp) (L+j):ℝ):=by
  rw [boltzmann_success_as_exp M mp (L+j)]
  change 1-exp (-a)≤1-exp (-((((L+j:ℕ):ℝ)+1)/M))
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply (le_div_iff₀ mp).mpr;push_cast;linarith only[cut,(Nat.cast_nonneg j:0≤(j:ℝ))]

theorem mesh_normalization {M η B ε δ:ℝ}(mp:0<M)(ep:0<ε)(dp:0<δ)
    {m J w:ℕ}(small:(m:ℝ)≤η*M)(time:(J:ℝ)≤B*M)(width:(w:ℝ)≤B*M):
    (m:ℝ)*((J:ℝ)*w/δ^2)/(ε*(M*sqrt M))^2≤η*B^2/(δ^2*ε^2):=by
  have P:(m:ℝ)*(J:ℝ)*(w:ℝ)≤(η*M)*(B*M)*(B*M):=
    mul_le_mul (mul_le_mul small time (Nat.cast_nonneg J) ((Nat.cast_nonneg m).trans small)) width
      (Nat.cast_nonneg w) (mul_nonneg ((Nat.cast_nonneg m).trans small) ((Nat.cast_nonneg J).trans time))
  have E:(m:ℝ)*((J:ℝ)*w/δ^2)/(ε*(M*sqrt M))^2=
      ((m:ℝ)*J*w/M^3)/(δ^2*ε^2):=by
    rw [mul_pow,mul_pow,Real.sq_sqrt mp.le]
    field_simp [mp.ne',ep.ne',dp.ne']
  rw [E]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (pow_pos mp 3)).mpr
  exact P.trans_eq (by ring)

theorem actual_mesh_two_areas {M a η B ε:ℝ}(mp:0<M)(ap:0<a)(ep:0<ε)(C D:ℝ)
    (L N K w v n J m:ℕ)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (small:(m:ℝ)≤η*M)(time:(J:ℝ)≤B*M)(width:((2*N+w:ℕ):ℝ)≤B*M)(x y:ArrayPair L)
    (E:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v))):
    let q:=boltzTilt M mp
    let bad:=meshBad (@genuineWing (2*N+w) q L) L J m (ε*(M*sqrt M))
    ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v)))
      {z|z.1.1∈bad ∧ z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈E}
      ≤(atomFee C N*atomFee D K)*ENNReal.ofReal (η*B^2/((1-exp (-a))^2*ε^2)):=by
  intro q bad
  let δ:=1-exp (-a)
  have dp:0<δ:=sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ap))
  have U:0<ε*(M*sqrt M):=by positivity
  have hbad:(tailWingLaw q L (2*N+w)).real bad≤η*B^2/(δ^2*ε^2):=
    (true_mesh_probability q L J m dp U (fun i=>macro_success_floor mp cut i.val)).trans
      (mesh_normalization mp ep dp small time width)
  apply (both_shapes_bad_first M mp C D L N K w v n Np Kp eN eK x y bad E).trans
  apply mul_le_mul' le_rfl
  exact (ofReal_measureReal (μ:=tailWingLaw q L (2*N+w)) (s:=bad) (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal hbad)

#print axioms actual_mesh_two_areas
end KiwiLean.R007.BlockFourier.MacroBridge


