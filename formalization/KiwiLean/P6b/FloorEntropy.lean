import KiwiLean.P6b.FloorStirling
import KiwiLean.P6b.EntropyPrefactor

/-! The attained rounded factorial construction, normalized directly by
its actual mass-profile entropy and polynomial prefactor. -/
namespace KiwiLean.P6b.FloorParts
open Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem weight_mass_relative {a b : ℝ} (t : ℕ) (u v : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (ha : 0 < a) (hb : 0 < b) (hm : ∀ᶠ n in atTop, (t:ℝ)*u n+v n = 1) :
    Tendsto (fun n ↦ ((weight t n (u n) : ℝ) / n.factorial) /
      massPrefactor (parts t n (u n)) n) atTop (𝓝 1) := by
  have H := weight_relative t u v hu hv ha hb hm
  have hu₀ := (hu.eventually_const_lt ha).mono fun _ h ↦ le_of_lt h
  have hv₀ := (hv.eventually_const_lt hb).mono fun _ h ↦ le_of_lt h
  have hw := (tendsto_atTop.1 (big_tendsto u hu ha)) 1
  have hs := (tendsto_atTop.1 (small_tendsto t u v hu₀ hv hb hm)) 1
  apply H.congr'
  filter_upwards [hu₀,hv₀,hm,hw,hs,eventually_gt_atTop (0 : ℕ)] with n hu' hv' hm' hw' hs' hn
  have hpos (i : Fin (t+1)) : 0 < parts t n (u n) i := by
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i
    · simpa only [parts,Fin.snoc_last] using (show 0 < small t n (u n) by omega)
    · simpa only [parts,Fin.snoc_castSucc] using (show 0 < big n (u n) by omega)
  rw [stirlingModel_ratio_eq_massPrefactor _ n hn hpos (parts_sum (fits n hu' hv' hm'))]

#print axioms weight_mass_relative
end
end KiwiLean.P6b.FloorParts
