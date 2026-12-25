import KiwiLean.R007.StableEarlyWeightedCuts
import KiwiLean.R007.MarkedDyadicPath
/-! Change the frozen exponential packet to the true Gibbs temperature on
every physical threshold at once. The Gaussian readout can be completely
dependent on that packet, and the bound holds simultaneously for all
temperatures in the stable range. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.BlockFourier

theorem finite_observed_cut_read {n:ℕ}(k L:ℕ)(h:ℕ→ℝ)(hp:∀i,0<h i)(x:Fin n→ℕ)(v:Fin n→ℝ):
    (∑i∈range n,rowWeight k L i*observedError h hp x v i)=
    (∑i:Fin n,rowWeight k L i.val*(h i.val*centeredGeo (expSuccess (h i.val) (hp i.val)) (x i)))-
    (∑i:Fin n,rowWeight k L i.val*v i):=by
  rw [←Fin.sum_univ_eq_sum_range,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  simp only [observedError,dite_eq_left i.isLt,mul_sub]

theorem frozen_to_original_cut_path_short (L n:ℕ)(lp:0<L)(nl:n≤L):
    ∀ᵐx ∂expNoise n,∀ M:ℝ,∀mp:0<M,∀_sz:(L:ℝ)^2≤M,∀k:ℕ,∀v:Fin n→ℝ,
    let a:=fun i:ℕ=>((L:ℝ)+i)/M
    let h:=fun _:ℕ=>1/(L:ℝ)
    abs (∑i∈range n,rowWeight k L i*observedError a (fun _=>div_pos (by positivity) mp)
      (fun i=>rounded (a i.val) (x i)) v i)≤
    abs (∑i∈range n,rowWeight k L i*observedError h (fun _=>by dsimp only [h];positivity)
      (fun i=>rounded (h i.val) (x i)) v i)+min 1 ((k:ℝ)/L)*3:=by
  filter_upwards [frozen_weighted_rounding_short L n lp nl] with x hx M mp sz k v a h
  have ap(i:ℕ):0<a i:=by dsimp only [a];positivity
  have hp(i:ℕ):0<h i:=by dsimp only [h];positivity
  let F:=fun (d:ℕ→ℝ)(p:∀i,0<d i)=>∑i:Fin n,rowWeight k L i.val*
     (d i.val*centeredGeo (expSuccess (d i.val) (p i.val)) (rounded (d i.val) (x i)))
  let V:=∑i:Fin n,rowWeight k L i.val*v i
  rw [finite_observed_cut_read,finite_observed_cut_read]
  change |F a ap-V|≤|F h hp-V|+_
  have cost:|F a ap-F h hp|≤min 1 ((k:ℝ)/L)*3:=hx M mp sz k
  exact (abs_sub_le (F a ap) (F h hp) V).trans ((add_le_add cost (le_refl |F h hp-V|)).trans_eq (add_comm _ _))

theorem frozen_to_original_cut_path (L:ℕ)(lp:0<L):
    ∀ᵐx ∂expNoise L,∀ M:ℝ,∀mp:0<M,∀_sz:(L:ℝ)^2≤M,∀k:ℕ,∀v:Fin L→ℝ,
    let a:=fun i:ℕ=>((L:ℝ)+i)/M
    let h:=fun _:ℕ=>1/(L:ℝ)
    abs (∑i∈range L,rowWeight k L i*observedError a (fun _=>div_pos (by positivity) mp)
      (fun i=>rounded (a i.val) (x i)) v i)≤
    abs (∑i∈range L,rowWeight k L i*observedError h (fun _=>by dsimp only [h];positivity)
      (fun i=>rounded (h i.val) (x i)) v i)+min 1 ((k:ℝ)/L)*3:=frozen_to_original_cut_path_short L L lp le_rfl

#print axioms frozen_to_original_cut_path_short
#print axioms frozen_to_original_cut_path
end KiwiLean.R007.BlockApprox
