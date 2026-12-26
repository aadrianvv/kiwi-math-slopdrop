import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Multiplicative deconditioning at a polynomially small event. The
absolute costs are normalized by a lower bound for ONE probability;
no lower bound for the tilted probability is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Filter
open scoped Topology
theorem relative_from_additive {ι:Type*} {l:Filter ι} {e e' f A D R:ι→ℝ}
    (bounds:∀ᶠ i in l, 0<f i ∧ f i≤e i ∧ 0<A i ∧ 0≤D i ∧ 0≤R i ∧
        e i≤A i*(e' i+D i)+R i ∧ e' i≤A i*(e i+D i)+R i)
    (fee:Tendsto A l (𝓝 1)) (dose:Tendsto (fun i=>D i/f i) l (𝓝 0))
    (miss:Tendsto (fun i=>R i/f i) l (𝓝 0)):
    Tendsto (fun i=>e' i/e i) l (𝓝 1) :=by
  have cmp:∀ᶠ i in l, (1-R i/f i)/A i-D i/f i≤e' i/e i ∧
      e' i/e i≤A i*(1+D i/f i)+R i/f i :=by
    filter_upwards [bounds] with i h
    obtain ⟨fp,fe,ap,dp,rp,lo,hi⟩:=h
    have ep:=fp.trans_le fe
    have d:=div_le_div_of_nonneg_left dp fp fe
    have r:=div_le_div_of_nonneg_left rp fp fe
    have rat (x y:ℝ): (A i*(x+D i)+y)/e i = A i*(x/e i+D i/e i)+y/e i :=by ring
    have L:1≤A i*(e' i/e i+D i/e i)+R i/e i:=by
      have :=div_le_div_of_nonneg_right lo ep.le
      rwa [div_self ep.ne',rat] at this
    have U: e' i/e i≤A i*(1+D i/e i)+R i/e i:=by
      have :=div_le_div_of_nonneg_right hi ep.le
      rwa [rat,div_self ep.ne'] at this
    constructor
    · apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ ap).mpr
      nlinarith only [L,r,mul_le_mul_of_nonneg_left d ap.le]
    · exact U.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right d 1) ap.le) r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun i=>(1-R i/f i)/A i-D i/f i)
      (h:=fun i=>A i*(1+D i/f i)+R i/f i)
  · simpa only [Pi.div_apply,sub_zero,div_one] using (((tendsto_const_nhds (x:=(1:ℝ))).sub miss).div fee one_ne_zero).sub dose
  · simpa only [add_zero,mul_one] using (fee.mul ((tendsto_const_nhds (x:=(1:ℝ))).add dose)).add miss
  · exact cmp.mono fun _ h=>h.1
  · exact cmp.mono fun _ h=>h.2

#print axioms relative_from_additive
end KiwiLean.R007.BlockFourier.Temperature

