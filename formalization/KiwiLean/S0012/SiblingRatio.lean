import KiwiLean.S0012.SiblingNonatom
import KiwiLean.S0012.UnboundedPopulation
import KiwiLean.S0012.NormalizedUniform
import KiwiLean.S0012.DyadicTransition
import KiwiLean.S0012.ScheduleFlow

/-! The UNIF mass of the first child's cone has a continuous distribution.
In particular it misses the countable set of actual noisy transition
values even though the noisy transition itself depends on the full tree. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem product_ratio_null (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ,μ {x}=0) (hρ : ∀ᵐ y ∂ρ,0<y) (hx : ∀ᵐ x ∂μ,0<x) (r : ℝ) :
    (ρ.prod μ) {p : ℝ×ℝ | p.2/(p.2+p.1)=r}=0 := by
  let E := {p : ℝ×ℝ | p.2/(p.2+p.1)=r}
  have hmE : MeasurableSet E := measurableSet_eq_fun (measurable_snd.div (measurable_snd.add measurable_fst)) measurable_const
  rw [Measure.prod_apply hmE,←lintegral_zero (μ:=ρ)]
  apply lintegral_congr_ae
  filter_upwards [hρ] with y hy
  by_cases hr : r=1
  · have hs : Prod.mk y ⁻¹' E ≤ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [hx] with x hp h
      change x/(x+y)=r at h
      have e := (div_eq_iff (add_pos hp hy).ne').mp (h.trans hr)
      simp only [one_mul] at e; linarith
    exact le_antisymm ((measure_mono_ae hs).trans_eq measure_empty) (bot_le)
  · have hs : Prod.mk y ⁻¹' E ≤ᵐ[μ] ({r*y/(1-r)} : Set ℝ) := by
      filter_upwards [hx] with x hp h
      change x/(x+y)=r at h
      have e := (div_eq_iff (add_pos hp hy).ne').mp h
      change x=r*y/(1-r); apply (eq_div_iff (sub_ne_zero.mpr (fun h => hr h.symm))).mpr; nlinarith
    exact le_antisymm ((measure_mono_ae hs).trans_eq (hμ _)) (bot_le)

theorem ae_sibling_ratio_irrational (ν : Measure ℕ) [IsProbabilityMeasure ν] {W : Tree→ℝ}
    (hW : Measurable W) (hN : ∀ᵐ k ∂ν,2≤k) (hw : ∀ᵐ T ∂gw ν,0<W T)
    (hμ : ∀ t : ℝ,(gw ν).map W {t}=0) :
    ∀ᵐ T ∂gw ν,∀ q : ℚ,W (below T [0])/(W (below T [0])+olderSiblings W T)≠(q:ℝ) := by
  let ρ := (gw ν).map (olderSiblings W); let μ := (gw ν).map W
  let : IsProbabilityMeasure μ := by dsimp [μ];infer_instance
  let : IsProbabilityMeasure ρ := by dsimp [ρ];infer_instance
  have hm : ∀ᵐ x ∂μ,0<x := (ae_map_iff hW.aemeasurable measurableSet_Ioi).mpr hw
  have hr : ∀ᵐ x ∂ρ,0<x := by
    apply (ae_map_iff (measurable_olderSiblings hW).aemeasurable measurableSet_Ioi).mpr
    filter_upwards [olderSiblings_ae_ge ν hN (hw.mono fun _ h=>h.le),
      (below_preserving ν [1]).quasiMeasurePreserving.tendsto_ae hw] with T ht hp
    exact hp.trans_le ht
  apply ae_all_iff.mpr; intro q
  let E := {p : ℝ×ℝ | p.2/(p.2+p.1)=(q:ℝ)}
  have hmE : MeasurableSet E := measurableSet_eq_fun (measurable_snd.div (measurable_snd.add measurable_fst)) measurable_const
  have h := (olderSiblings_pair ν hW).measure_preimage hmE.nullMeasurableSet
  have hzero := h.trans (product_ratio_null ρ μ hμ hr hm (q:ℝ))
  apply ae_iff.mpr
  simpa only [not_not,E,Set.preimage_ofPred_eq] using hzero

/-- For almost every heavy-law tree, the true local split at the root was
already unequal to UNIF. No independence between that split and W is used. -/
theorem Schedule.heavy_not_unif (s : Schedule) :
    ∀ᵐ T ∂gw offspring,s.actualFlow T≠limitUniform (5/2) T := by
  let m : ℝ := 5/2
  let W := popLimit m
  have hm : 0<m := by norm_num [m]
  obtain ⟨hI,hmean,hgood⟩:=heavy_population_law
  have hp : ∀ᵐ T ∂gw offspring,0<W T := hgood.mono fun T h => by simpa [W,m] using (h.1 []).1
  have hs : ∀ᵐ T ∂gw offspring,W T=(∑ i∈Finset.range (T []),W (below T [i]))/m :=
    hgood.mono fun T h => by simpa [W,m] using (h.1 []).2
  have hu := population_upper_unbounded offspring heavy_has_large_atom (measurable_popLimit m) hI hmean hm hs
  have hμ := smoothing_nonatoms offspring (measurable_popLimit m) hm offspring_ge_two (hp.mono fun _ h=>h.le) hu hs
  have H := ae_sibling_ratio_irrational offspring (measurable_popLimit m) offspring_ge_two hp hμ
  filter_upwards [H,hgood,hs,(root_preserving offspring).quasiMeasurePreserving.tendsto_ae offspring_ge_two] with T hT hg hsm hN
  intro he
  have ht : 0<T [] := by change 2≤T [] at hN; omega
  have hleg : Legal T [0] := ⟨ht,trivial⟩
  have hr : 0<W T := by simpa [W,m] using (hg.1 []).1
  have hc : 0≤W (below T [0]) := (hg.1 [0]).1.le
  have eqU := limitUniform_cone hm hg.1 [0] hleg
  have eqA := s.actualFlow_append T [] 0
  simp only [List.nil_append,s.actualFlow_empty,one_mul,below_nil,s.childLaw_apply T ht] at eqA
  rw [he,eqU] at eqA
  simp only [List.length_cons,List.length_nil,Nat.zero_add,pow_one] at eqA
  have e := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg hc (mul_pos hm hr).le) (s.transition_pos T ht).le).mp eqA
  have E : W (below T [0])+olderSiblings W T=m*W T := by
    calc
      _ = ∑ i∈Finset.range (T []),W (below T [i]) := Finset.add_sum_erase (Finset.range (T [])) (fun i=> W (below T [i])) (Finset.mem_range.mpr ht)
      _ = _ := by rw [hsm];field_simp [hm.ne']
  obtain ⟨q,hq⟩:=s.transition_rat T 0
  apply hT q
  rw [E]; exact e.trans hq.symm

#print axioms Schedule.heavy_not_unif
end
end KiwiLean.S0012
