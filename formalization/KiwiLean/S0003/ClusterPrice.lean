import KiwiLean.S0003.ClusterCensus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
/-! Price each actual connected-component class using its one-path
avoidance bound. A strict excess in one cluster beats every polynomial
local packing loss; disjoint components need not be independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset Filter Real
open scoped Topology

theorem cluster_price_bound {I X:Type*} [Fintype I] [PseudoMetricSpace X] {k:ℕ}
    (site:I→X) {D:ℝ} (dn:0≤D) (q B:ℕ) (u δ C A:ℝ) (cn:0≤C)
    (J:(Fin k→I)→ℝ) (size:(Fintype.card I:ℝ)*exp (-u) ≤ A)
    (bb:∀v:I,(univ.filter (fun t:I=>dist (site t) (site v)≤(k:ℝ)*D)).card≤B)
    (one:∀w∈clusterTuples (k:=k) site D q, J w ≤ C*exp (-((q:ℝ)+δ)*u)) :
    ∑w∈clusterTuples (k:=k) site D q,J w ≤
      ((k:ℝ)^k*C*A^q) * ((B:ℝ)^(k-q)*exp (-δ*u)) := by
  classical
  let T:=clusterTuples (k:=k) site D q
  have count : (T.card:ℝ) ≤ (k:ℝ)^k * ((Fintype.card I:ℝ)^q*(B:ℝ)^(k-q)) := by
    exact_mod_cast cluster_tuple_count (k:=k) site dn q B bb
  have ep : exp (-((q:ℝ)+δ)*u) = (exp (-u))^q * exp (-δ*u) := by
    rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;ring
  have ns : 0 ≤ (Fintype.card I:ℝ)*exp (-u) := by positivity
  calc
    _ ≤ ∑_w∈T,C*exp (-((q:ℝ)+δ)*u) := sum_le_sum one
    _ = (T.card:ℝ)*(C*exp (-((q:ℝ)+δ)*u)) := by simp
    _ ≤ ((k:ℝ)^k*((Fintype.card I:ℝ)^q*(B:ℝ)^(k-q))) *
          (C*exp (-((q:ℝ)+δ)*u)) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = ((k:ℝ)^k*C*((Fintype.card I:ℝ)*exp (-u))^q) * ((B:ℝ)^(k-q)*exp (-δ*u)) := by
      rw [ep,mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ns size _) (by positivity)

/-- Precisely the asymptotic summability used for the actual near center tuples,
uniform in initial law through the sole prefactor C. -/
theorem negligible_cluster_class {ι X:Type*} [PseudoMetricSpace X] (F:Filter ι)
    {I:ι→Type*} [∀i,Fintype (I i)] (site:∀i,I i→X) (D u:ι→ℝ) (B:ι→ℕ)
    (k q p:ℕ) (δ C A H:ℝ) (dp:0<δ) (cn:0≤C) (an:0≤A)
    (J:∀i,(Fin k→I i)→ℝ) (jn:∀i w,0≤J i w)
    (large:Tendsto u F atTop)
    (geom:∀ᶠ i in F, 0≤D i ∧ (Fintype.card (I i):ℝ)*exp (-u i)≤A ∧
      (∀v:I i,(univ.filter (fun t:I i=>dist (site i t) (site i v)≤(k:ℝ)*D i)).card≤B i) ∧
      (B i:ℝ)^(k-q)≤H*(u i)^p)
    (price:∀ᶠ i in F, ∀w∈clusterTuples (k:=k) (site i) (D i) q,
          J i w≤C*exp (-((q:ℝ)+δ)*(u i))) :
    Tendsto (fun i=>∑w∈clusterTuples (k:=k) (site i) (D i) q,J i w) F (𝓝 0) := by
  have tail : Tendsto (fun i=>(u i)^p*exp (-δ*u i)) F (𝓝 0) := by
    simpa only [Real.rpow_natCast,Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) δ dp).comp large
  let K:ℝ:=(k:ℝ)^k*C*A^q
  have kn:0≤K:=by dsimp [K];positivity
  have upper:Tendsto (fun i=>(K*H)*((u i)^p*exp (-δ*u i))) F (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=K*H)).mul tail
  apply squeeze_zero' (Filter.Eventually.of_forall (fun i=>sum_nonneg (fun w _=>jn i w))) _ upper
  filter_upwards [geom,price] with i g h
  apply (cluster_price_bound (site i) g.1 q (B i) (u i) δ C A cn (J i) g.2.1 g.2.2.1 h).trans
  change K*(_*_) ≤ _
  calc
    _ ≤ K*(H*(u i)^p*exp (-δ*u i)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right g.2.2.2 (exp_pos _).le) kn
    _ = _ := by ring

#print axioms cluster_price_bound
#print axioms negligible_cluster_class
end KiwiLean.S0003
