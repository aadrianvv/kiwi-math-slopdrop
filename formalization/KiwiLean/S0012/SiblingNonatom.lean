import KiwiLean.S0012.FreshSelection
import KiwiLean.S0012.AtomMaximum

/-! The first child's normalized population, the root degree, and the sum of
the remaining children are treated on the actual product tree, not
postulated independent after size biasing. For unbounded positive support
and at least two children this rules out every atom in the limit law. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def olderSiblings (W : Tree→ℝ) (T : Tree) : ℝ := ∑ i∈(Finset.range (T [])).erase 0,W (below T [i])
def firstCone : Set Address := {w | ∃ u : Address,w=0::u}

theorem measurable_olderSiblings {W : Tree→ℝ} (hW : Measurable W) : Measurable (olderSiblings W) := by
  let f (k : ℕ) (T : Tree) := ∑ i∈(Finset.range k).erase 0,W (below T [i])
  have hm : Measurable (fun p : ℕ×Tree => f p.1 p.2) :=
    measurable_from_prod_countable_right (fun k => show Measurable (f k) from Finset.measurable_fun_sum _ (fun i _ => hW.comp (measurable_below [i])))
  have hg : Measurable (fun T : Tree => (T [],T)) := (measurable_pi_apply []).prodMk measurable_id
  exact hm.comp hg

theorem olderSiblings_reads_outside {W : Tree→ℝ} (hW : Measurable W) :
    Measurable[coords firstConeᶜ] (olderSiblings W) := by
  apply measurable_of_reads_only (measurable_olderSiblings hW); intro T U h
  have he : T []=U [] := h (by rintro ⟨u,hu⟩; cases hu)
  unfold olderSiblings; rw [he]; apply Finset.sum_congr rfl; intro i hi
  congr 1; funext w
  apply h; rintro ⟨u,hu⟩
  exact (Finset.mem_erase.mp hi).1 (List.cons.inj hu).1

theorem firstChild_reads_inside : Measurable[coords firstCone] (fun T => below T [0]) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (fun T : Tree => fun u => T (0::u)) _ ≤ _
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le; intro u
  exact le_iSup_of_le (0::u) (le_iSup_of_le (show 0::u∈firstCone from ⟨u,rfl⟩) le_rfl)

theorem olderSiblings_pair (ν : Measure ℕ) [IsProbabilityMeasure ν] {W : Tree→ℝ} (hW : Measurable W) :
    MeasurePreserving (fun T : Tree => (olderSiblings W T,W (below T [0]))) (gw ν)
      (((gw ν).map (olderSiblings W)).prod ((gw ν).map W)) := by
  have hm := measurable_olderSiblings hW; have hw := hW.comp (measurable_below [0])
  refine ⟨hm.prodMk hw,?_⟩
  have hi : IndepFun (olderSiblings W) (fun T => W (below T [0])) (gw ν) :=
    indepFun_iff_measure_inter_preimage_eq_mul.mpr (fun A B hA hB =>
      (Indep_iff _ _ _).mp (coords_independent ν (disjoint_compl_left (a:=firstCone))) _ _
        (olderSiblings_reads_outside hW hA) ((hW.comp firstChild_reads_inside) hB))
  change (gw ν).map (fun T => (olderSiblings W T,(W ∘ fun T => below T [0]) T)) = _
  rw [hi.map_prod_eq_prod_map_map hm.aemeasurable hw.aemeasurable]
  congr 1
  rw [←Measure.map_map hW (measurable_below [0]),(below_preserving ν [0]).map_eq]

theorem olderSiblings_ae_ge (ν : Measure ℕ) [IsProbabilityMeasure ν] {W : Tree→ℝ}
    (hN : ∀ᵐ k ∂ν,2≤k) (hWp : ∀ᵐ T ∂gw ν,0≤W T) :
    ∀ᵐ T ∂gw ν,W (below T [1])≤olderSiblings W T := by
  have hall : ∀ᵐ T ∂gw ν,∀ i : ℕ,0≤W (below T [i]) := ae_all_iff.mpr
    (fun i=>(below_preserving ν [i]).quasiMeasurePreserving.tendsto_ae hWp)
  filter_upwards [hall,(root_preserving ν).quasiMeasurePreserving.tendsto_ae hN] with T ht hn
  exact Finset.single_le_sum (f:=fun i=>W (below T [i])) (fun i _ => ht i)
    (Finset.mem_erase.mpr ⟨by decide,Finset.mem_range.mpr hn⟩)

theorem smoothing_nonatoms (ν : Measure ℕ) [IsProbabilityMeasure ν] {W : Tree→ℝ}
    (hW : Measurable W) {m : ℝ} (hm : 0<m) (hN : ∀ᵐ k ∂ν,2≤k)
    (hWp : ∀ᵐ T ∂gw ν,0≤W T) (hu : ∀ t : ℝ,0<gw ν {T | t<W T})
    (hsm : ∀ᵐ T ∂gw ν,W T=(∑ i∈Finset.range (T []),W (below T [i]))/m) :
    ∀ t : ℝ, (gw ν).map W {t}=0 := by
  let μ := (gw ν).map W
  let ρ := (gw ν).map (olderSiblings W)
  let : IsProbabilityMeasure μ := by dsimp [μ];infer_instance
  let : IsProbabilityMeasure ρ := by dsimp [ρ];infer_instance
  have hn : ∀ᵐ x ∂μ, 0≤x := (ae_map_iff hW.aemeasurable measurableSet_Ici).mpr hWp
  have hInf (t : ℝ) : 0<ρ (Set.Ioi t) := by
    change 0<(gw ν).map (olderSiblings W) (Set.Ioi t)
    rw [Measure.map_apply (measurable_olderSiblings hW) measurableSet_Ioi]
    have hE := (below_preserving ν [1]).measure_preimage (s:={T | t<W T}) (measurableSet_lt measurable_const hW).nullMeasurableSet
    apply (hu t).trans_le
    rw [←hE]; apply measure_mono_ae
    filter_upwards [olderSiblings_ae_ge ν hN hWp] with T hh h
    exact h.trans_le hh
  apply atomless_of_shift_smoothing μ ρ hn hInf m
  intro t
  have hx : MeasurableSet {yx : ℝ×ℝ | yx.2+yx.1=m*t} :=
    measurableSet_eq_fun (measurable_snd.add measurable_fst) measurable_const
  rw [← (olderSiblings_pair ν hW).measure_preimage hx.nullMeasurableSet]
  change ((gw ν).map W) {t} = _
  rw [Measure.map_apply hW (measurableSet_singleton _)]
  apply measure_congr
  filter_upwards [hsm,(root_preserving ν).quasiMeasurePreserving.tendsto_ae hN] with T hs hT
  have he : W (below T [0])+olderSiblings W T = ∑ i∈Finset.range (T []),W (below T [i]) :=
    Finset.add_sum_erase (Finset.range (T [])) (fun i=> W (below T [i])) (Finset.mem_range.mpr (by change 2≤T [] at hT; omega : 0 < T []))
  change (W T=t) = (W (below T [0])+olderSiblings W T=m*t)
  rw [he,hs,div_eq_iff hm.ne',mul_comm t m]

#print axioms smoothing_nonatoms
end
end KiwiLean.S0012
