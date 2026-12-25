import KiwiLean.R007.ExactFourWingErrorPrice
import KiwiLean.R007.ExactPinnedMeshPrice
/-! Remove the complete original late comparison mesh under BOTH
independent area pins. A single event per wing controls all integer
cuts on that wing, with no factor for the number of grid points. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal
theorem true_four_mesh_price {M a η B ε:ℝ}(mp:0<M)(ap:0<a)(ep:0<ε)(C D:ℝ)
    (L N K w v n J m:ℕ)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (small:(m:ℝ)≤η*M)(time:(J:ℝ)≤B*M)(dy:((2*N+w:ℕ):ℝ)≤B*M)(dz:((2*K+v:ℕ):ℝ)≤B*M)
    (x y:ArrayPair L)(E:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v))):
    let q:=boltzTilt M mp
    let bad:=fun t=>meshBad (@genuineWing t q L) L J m (ε*(M*sqrt M))
    ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v)))
      {z|((z.1.1∈bad _ ∨ z.1.2∈bad _) ∨ (z.2.1∈bad _ ∨ z.2.2∈bad _)) ∧
        z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈E}
      ≤(atomFee C N*atomFee D K)*(4*ENNReal.ofReal (η*B^2/((1-exp (-a))^2*ε^2))):=by
  intro q bad
  let δ:=1-exp (-a)
  have dp:0<δ:=sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ap))
  have U:0<ε*(M*sqrt M):=by positivity
  let price:=ENNReal.ofReal (η*B^2/(δ^2*ε^2))
  have wing(t:ℕ)(w:((t:ℕ):ℝ)≤B*M):tailWingLaw q L t (bad t)≤price:=by
    rw [←ofReal_measureReal (μ:=tailWingLaw q L t) (s:=bad t) (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    exact (true_mesh_probability q L J m dp U (fun i=>macro_success_floor mp cut i.val)).trans
      (mesh_normalization mp ep dp small time w)
  apply (true_four_bad_wings M mp C D L N K w v n Np Kp eN eK x y (bad _) (bad _) (bad _) (bad _) E).trans
  apply mul_le_mul' le_rfl
  calc _≤(price+price)+(price+price):=add_le_add (add_le_add (wing _ dy) (wing _ dy)) (add_le_add (wing _ dz) (wing _ dz))
       _=4*price:=by ring
#print axioms true_four_mesh_price
end KiwiLean.R007.BlockFourier.MacroBridge

