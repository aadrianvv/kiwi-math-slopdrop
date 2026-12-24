import KiwiLean.R404.TriangularArmGluing

/-!
# Reflection of the Bernoulli parameter

The four-arm box test uses two paths of each color; its literal
support does not depend on which color is called white. For the
annular one-arm test we also move the center to the origin by
translation before applying a point estimate.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398 MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

theorem dual_dual (p : Icc (0:ℝ) 1) : unitInterval.symm (unitInterval.symm p) = p := by
  apply Subtype.ext
  change 1-(1-(p:ℝ)) = (p:ℝ)
  ring

theorem measurePreserving_flipColors (p : Icc (0:ℝ) 1) :
    MeasurePreserving flipColors (siteLaw p) (siteLaw (unitInterval.symm p)) := by
  refine ⟨measurable_flipColors,?_⟩
  change (Measure.infinitePi (fun _ : Site => bernoulliMeasure true false p)).map
    (fun ω x => !ω x) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete)]
  change (Measure.infinitePi (fun _ : Site => (bernoulliMeasure true false p).map Bool.not)) =
    Measure.infinitePi (fun _ : Site => bernoulliMeasure true false (unitInterval.symm p))
  simp only [map_bernoulliMeasure,Bool.not_true,Bool.not_false]
  simp only [bernoulliMeasure_def,dual_dual,add_comm]

theorem four_flip {x : Site} {ω : Config} {k : ℕ} (h : FourBox (flipColors ω) x k) :
    FourBox ω x k := by
  obtain ⟨W⟩ := h
  refine ⟨⟨fun i => W.region i.swap,fun i => W.source i.swap,fun i => W.target i.swap,
    ?_,?_,fun i => W.starts i.swap,fun i => W.ends i.swap,fun i => W.walk i.swap⟩⟩
  · intro i j ne
    exact W.disjoint (fun h => ne (by simpa using congrArg Sum.swap h))
  rintro (i|i) q hq
  · obtain ⟨b,inBox⟩ := W.colored (Sum.inr i) hq
    change (!ω q) = false at b
    exact ⟨show ω q = true by simpa using b,inBox⟩
  · obtain ⟨b,inBox⟩ := W.colored (Sum.inl i) hq
    change (!ω q) = true at b
    exact ⟨show ω q = false by simpa using b,inBox⟩

theorem four_flip_prob (p : Icc (0:ℝ) 1) (x : Site) (k : ℕ) :
    (siteLaw (unitInterval.symm p)).real {ω | FourBox ω x k} ≤
      (siteLaw p).real {ω | FourBox ω x k} := by
  have meas := (reads_fourBox x k).asColors.measurableSet (finite_boxAround x k)
  rw [← (measurePreserving_flipColors p).map_eq,map_measureReal_apply measurable_flipColors meas]
  exact measureReal_mono (fun _ h => four_flip h)

theorem annulus_at_le_origin (p : Icc (0:ℝ) 1) (x : Site) (s t : ℕ) :
    (siteLaw p).real {ω | OpenAnnulus ω x s t} ≤
      (siteLaw p).real {ω | OpenAnnulus ω 0 s t} := by
  have meas := (reads_openAnnulus 0 s t).asColors.measurableSet
    ((finite_boxAround 0 t).subset inter_subset_left)
  have he : (siteLaw p).real (shiftConfig x ⁻¹' {ω | OpenAnnulus ω 0 s t}) =
      (siteLaw p).real {ω | OpenAnnulus ω 0 s t} := by
    rw [← map_measureReal_apply (measurePreserving_shiftConfig p x).measurable meas,
      (measurePreserving_shiftConfig p x).map_eq]
  rw [← he]
  refine measureReal_mono ?_
  rintro ω ⟨u,v,hu,hv,path⟩
  have e (q : Site) : latticeDist 0 (-x+q) = latticeDist x q := by
    simpa only [neg_add_cancel] using latticeDist_add_left (-x) x q
  refine ⟨-x+u,-x+v,(e u).trans hu,(e v).trans hv,path.add_left (-x) ?_⟩
  intro q hq
  refine ⟨?_,?_,?_⟩
  · change ω (x+(-x+q)) = true
    simpa only [← add_assoc,add_neg_cancel,zero_add] using (show ω q = true from hq.1)
  · change latticeDist 0 (-x+q) ≤ t
    rw [e]
    exact hq.2.1
  · change ¬ latticeDist 0 (-x+q) ≤ s-1
    rw [e]
    exact hq.2.2

end
end KiwiLean.R404.Triangular.Pivotal
