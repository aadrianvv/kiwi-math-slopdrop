import KiwiLean.R007.CappedBarrierMarks
import KiwiLean.R007.MarkedCausalLimit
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
    (ma:MeasurableSet A) (mb:MeasurableSet B):MeasurableSet (joinMark A B):=
  ((Measurable.of_eval (fun i=>measurable_pi_apply (.inl i))) ma).inter
    ((Measurable.of_eval (fun j=>measurable_pi_apply (.inr j))) mb)

theorem joined_afterMark {Ω ι κ S:Type} (Z:ℝ→Ω→S) (q:ι→ℝ) (r:κ→ℝ)
    (s:ℝ) (A:Set (ι→S)) (B:Set (κ→S)):
    afterMark Z (Sum.elim q r) s (joinMark A B)=afterMark Z q s A∩afterMark Z r s B:=rfl

theorem stationary_marked_soft_proxies {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    let Z:=state J hidden
    ∃ (θ:ℝ) (left right:Set Ω→ℝ),0≤θ ∧
    ∀ L:ℝ,∀hL:0≤L,∀D η e:ℝ,∀{H:Set (Prior State)},MeasurableSet H→
    ∀{κ:Type} [Countable κ],∀(q:κ→ℝ), (∀i,0≤q i)→∀{G:Set (κ→State)},MeasurableSet G→
      Tendsto (fun S=>exp (θ*S)*P.real ((twoSoftCaps Z L D η e S∩prior Z 0 ⁻¹' H)∩afterMark Z q S G))
        atTop (𝓝 (right (afterMark Z (rightWindowTime L) 0 (rightSoftCap L D η e)∩afterMark Z q 0 G)*
          left (prior Z 0 ⁻¹' (leftSoftCap L hL D η e∩H)))) := by
  intro Z
  obtain ⟨θ,left,right,hθ,K⟩:=stationary_mark_prefactors law
  refine ⟨θ,left,right,hθ,?_⟩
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
  rw [←two_soft_caps_eq Z L hL D η e S,preimage_inter]
  congr 2
  ext w
  simp only [Set.mem_inter_iff]
  tauto
#print axioms stationary_marked_soft_proxies
end KiwiLean.R007.Gaussian
