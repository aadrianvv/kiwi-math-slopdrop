import KiwiLean.R007.ExactUniformShiftPrice
/-! Remove a finite cut grid without a conditioned functional CLT.
Lower and upper finite-grid prices converge at every fixed mesh, a
SINGLE correctly normalized error controls the two lattice-pinned
approximations, and a single Gaussian minimum strip controls each
refinement without multiplying by the number of grid points. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem mesh_diagonal (p:ℕ→ℝ)(l h:ℕ→ℕ→ℝ)(L H err:ℕ→ℝ)(target:ℝ)
    (lp:∀j,Tendsto (l j) atTop (𝓝 (L j)))(hp:∀j,Tendsto (h j) atTop (𝓝 (H j)))
    (lc:Tendsto L atTop (𝓝 target))(hc:Tendsto H atTop (𝓝 target))(ec:Tendsto err atTop (𝓝 0))
    (br:∀j,∀ᶠ n in atTop,l j n-err j≤p n ∧ p n≤h j n+err j):Tendsto p atTop (𝓝 target):=by
  apply tendsto_order.mpr
  constructor
  · intro c cc
    have V:Tendsto (fun j=>L j-err j) atTop (𝓝 target):=by simpa only[sub_zero] using lc.sub ec
    obtain ⟨j,hj⟩:=(V.eventually (Ioi_mem_nhds cc)).exists
    have E:=((lp j).sub_const (err j)).eventually (Ioi_mem_nhds hj)
    filter_upwards [E,br j] with n a b;exact a.trans_le b.1
  · intro c cc
    have V:Tendsto (fun j=>H j+err j) atTop (𝓝 target):=by simpa only[add_zero] using hc.add ec
    obtain ⟨j,hj⟩:=(V.eventually (Iio_mem_nhds cc)).exists
    have E:=((hp j).add_const (err j)).eventually (Iio_mem_nhds hj)
    filter_upwards [E,br j] with n a b;exact b.2.trans_lt a

theorem finite_gaussian_mesh_to_full {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (m:ℕ→Ω→ℝ)(me:∀j,Measurable (m j))(down:Antitone (fun j=>{w|0≤m j w}))
    (r fee err:ℕ→ℝ)(rp:∀j,0≤r j)(band:∀j,μ.real {w|abs (m j w)≤r j}≤fee j)
    (fp:Tendsto fee atTop (𝓝 0))(ep:Tendsto err atTop (𝓝 0))
    (weight:ℝ)(p:ℕ→ℝ)(l h:ℕ→ℕ→ℝ)
    (lp:∀j,Tendsto (l j) atTop (𝓝 (weight*μ.real {w|r j≤m j w})))
    (hp:∀j,Tendsto (h j) atTop (𝓝 (weight*μ.real {w|-r j≤m j w})))
    (br:∀j,∀ᶠ n in atTop,l j n-err j≤p n ∧ p n≤h j n+err j):
    Tendsto p atTop (𝓝 (weight*μ.real {w|∀j,0≤m j w})):=by
  let A:=fun j=>{w|0≤m j w}
  let P:=fun j=>{w|r j≤m j w}
  let Q:=fun j=>{w|-r j≤m j w}
  let B:=fun j=>{w|abs (m j w)≤r j}
  let target:=μ.real {w|∀j,0≤m j w}
  have ma(j):MeasurableSet (A j):=measurableSet_le measurable_const (me j)
  have lim:Tendsto (fun j=>μ.real (A j)) atTop (𝓝 target):=by
    have E:(⋂j,A j)={w|∀j,0≤m j w}:=by ext w;exact mem_iInter
    have K:=tendsto_measure_iInter_atTop (fun j=>(ma j).nullMeasurableSet) down ⟨0,measure_ne_top μ _⟩
    rw [E] at K
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp K
  have P₁(j):μ.real (A j)-fee j≤μ.real (P j):=by
    have sub:A j⊆P j∪B j:=by
      intro w hw;change 0≤m j w at hw;by_cases a:r j≤m j w
      · exact Or.inl a
      · exact Or.inr (by change |m j w|≤r j;rw[abs_of_nonneg hw];exact (lt_of_not_ge a).le)
    have H:μ.real (A j)≤μ.real (P j)+μ.real (B j):=(measureReal_mono sub).trans (measureReal_union_le _ _)
    linarith only[H,band j]
  have P₂(j):μ.real (P j)≤μ.real (A j):=measureReal_mono (fun _ hw=>(rp j).trans hw)
  have Q₁(j):μ.real (A j)≤μ.real (Q j):=measureReal_mono (fun _ hw=>(neg_nonpos.mpr (rp j)).trans hw)
  have Q₂(j):μ.real (Q j)≤μ.real (A j)+fee j:=by
    have sub:Q j⊆A j∪B j:=by
      intro w hw;change -r j≤m j w at hw;by_cases a:0≤m j w
      · exact Or.inl a
      · exact Or.inr (by change |m j w|≤r j;rw[abs_of_neg (lt_of_not_ge a)];linarith only[hw])
    exact ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans (add_le_add le_rfl (band j))
  have L:Tendsto (fun j=>μ.real (P j)) atTop (𝓝 target):=tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only[sub_zero] using lim.sub fp) lim P₁ P₂
  have H:Tendsto (fun j=>μ.real (Q j)) atTop (𝓝 target):=tendsto_of_tendsto_of_tendsto_of_le_of_le
    lim (by simpa only[add_zero] using lim.add fp) Q₁ Q₂
  exact mesh_diagonal p l h _ _ err (weight*target) lp hp (L.const_mul _) (H.const_mul _) ep br
#print axioms finite_gaussian_mesh_to_full
end KiwiLean.R007.BlockFourier.MacroBridge

