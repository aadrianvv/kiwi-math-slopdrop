import KiwiLean.R007.CappedBarrierMarks
/-! Genuine rank-one factorization for the two fixed soft cap windows with
arbitrary extra endpoint observations. These need not be monotone or
non-null; subtracting probabilities for small pin widths is a separate step. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal KiwiLean.P4a.Moving
open scoped ENNReal Topology

def joinMark {ι κ S:Type} (A:Set (ι→S)) (B:Set (κ→S)):Set ((ι⊕κ)→S):=
  (fun z i=>z (.inl i)) ⁻¹' A ∩ (fun z j=>z (.inr j)) ⁻¹' B

theorem joinMark_meas {ι κ S:Type} [MeasurableSpace S] {A:Set (ι→S)} {B:Set (κ→S)}
    (ma:MeasurableSet A) (mb:MeasurableSet B):MeasurableSet (joinMark A B):=by
  have a:Measurable (fun z:(ι⊕κ)→S=>fun i:ι=>z (Sum.inl i)):=Measurable.of_eval (fun _=>measurable_pi_apply _)
  have b:Measurable (fun z:(ι⊕κ)→S=>fun i:κ=>z (Sum.inr i)):=Measurable.of_eval (fun _=>measurable_pi_apply _)
  exact (a ma).inter (b mb)

theorem joined_afterMark {Ω ι κ S:Type} (Z:ℝ→Ω→S) (q:ι→ℝ) (r:κ→ℝ)
    (s:ℝ) (A:Set (ι→S)) (B:Set (κ→S)):
    afterMark Z (Sum.elim q r) s (joinMark A B)=afterMark Z q s A∩afterMark Z r s B:=rfl

def SoftMarkedPair {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (Z:ℝ→Ω→State)
    (θ:ℝ) (left right:Set Ω→ℝ):Prop:=
    ∀ L:ℝ,∀hL:0≤L,∀D η e:ℝ,∀{H:Set (Prior State)},MeasurableSet H→
    ∀{κ:Type} [Countable κ],∀(q:κ→ℝ), (∀i,0≤q i)→∀{G:Set (κ→State)},MeasurableSet G→
      Tendsto (fun S=>exp (θ*S)*P.real ((twoSoftCaps Z L D η e S∩prior Z 0 ⁻¹' H)∩afterMark Z q S G))
        atTop (𝓝 (right (afterMark Z (rightWindowTime L) 0 (rightSoftCap L D η e)∩afterMark Z q 0 G)*
          left (prior Z 0 ⁻¹' (leftSoftCap L hL D η e∩H))))

theorem soft_marked_pair_of_past_future {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (Z:ℝ→Ω→State)
    (θ:ℝ) (left right:Set Ω→ℝ)
    (K:∀ {A:Set (Prior State)}, MeasurableSet A → ∀ {ι:Type} [Countable ι]
      (q:ι→ℝ), (∀i,0≤q i) → ∀ {B:Set (ι→State)},MeasurableSet B →
      Tendsto (fun t=>exp (θ*t)*P.real (((prior Z 0 ⁻¹' A)∩window Z readout (grid t) 0)∩afterMark Z q t B))
        atTop (𝓝 (right (afterMark Z q 0 B)*left (prior Z 0 ⁻¹' A)))):
    SoftMarkedPair P Z θ left right := by
  intro L hL D η e H mh κ _ q hq G mg
  have p:∀i,0≤Sum.elim (rightWindowTime L) q i:=by
    rintro (i|j)
    · exact right_window_nonneg hL i
    · exact hq j
  have E:=K ((left_soft_cap_meas L hL D η e).inter mh) (Sum.elim (rightWindowTime L) q) p
    (joinMark_meas (right_soft_cap_meas L D η e) mg)
  simp_rw [joined_afterMark] at E
  apply E.congr'
  apply Eventually.of_forall
  intro S
  apply congrArg (fun V:Set Ω=>exp (θ*S)*P.real V)
  rw [←two_soft_caps_eq Z L hL D η e S,preimage_inter]
  ext w
  simp only [Set.mem_inter_iff]
  tauto
#print axioms soft_marked_pair_of_past_future
end KiwiLean.R007.Gaussian
