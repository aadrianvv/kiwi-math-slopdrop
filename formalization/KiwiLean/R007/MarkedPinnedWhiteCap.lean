import KiwiLean.R007.ShiftedMarkedWindow
import KiwiLean.R007.ArbitraryBorelPins
/-! Genuine joint equality for all clipped barrier inequalities, both
exterior coordinates, and arbitrary Borel marks on two families of cap
positions. The marks may have null mass; no decorrelation is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Real KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal

def markedWhiteCap {Ω ι κ:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (L S D η e:ℝ) (l:ι→Iic (0:ℝ)) (r:κ→ℝ)
    (A:Set (ι→ℝ)) (B:Set (κ→ℝ)):Set Ω:=
  {w|(∀i,J (load (capTime L S i)) w≤capThreshold L D η i) ∧
    (fun i=>J (load (L+(l i:ℝ))) w)∈A ∧ (fun j=>J (load (L+(S+r j))) w)∈B}∩whiteBox J (L+S+L) 0 e

theorem marked_pinned_white_cap {Ω Ω' ι κ:Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P:Measure Ω}
    {Q:Measure Ω'} {J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (law':∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q)
    {L S:ℝ} (hL:0≤L) (hS:0≤S) (D η e:ℝ) (l:ι→Iic (0:ℝ)) (r:κ→ℝ)
    (hl:∀i,-L≤(l i:ℝ)) (hr:∀j,r j∈Icc 0 L) (A:Set (ι→ℝ)) (B:Set (κ→ℝ))
    (ma:MeasurableSet A) (mb:MeasurableSet B):
    let Z:=state I hidden
    P.real (markedWhiteCap J L S D η e l r A B)=
    Q.real ((twoSoftCaps Z L D η e S∩prior Z 0 ⁻¹' pastPositionMark l A)∩afterMark Z r S (futurePositionMark B)):=by
  intro Z
  let s:CapIndex⊕(ι⊕κ)→ℝ:=Sum.elim (capTime L S) (Sum.elim (fun i=>L+(l i:ℝ)) (fun j=>L+(S+r j)))
  have hs:∀i,s i∈Icc 0 (L+S+L):=by
    rintro (q|i|j)
    · exact cap_time_mem hL hS q
    · change L+(l i:ℝ)∈_;have a:(l i:ℝ)≤0:=(l i).property;have b:=hl i;constructor <;> linarith
    · change L+(S+r j)∈_;obtain ⟨a,b⟩:=hr j;constructor <;> linarith
  let E:Set ((CapIndex⊕(ι⊕κ))→ℝ):={x|(∀i,x (.inl i)≤capThreshold L D η i) ∧
    (fun i=>x (.inr (.inl i)))∈A ∧ (fun j=>x (.inr (.inr j)))∈B}
  have me:MeasurableSet E:=by
    have m1:MeasurableSet {x:((CapIndex⊕(ι⊕κ))→ℝ)|∀i,x (.inl i)≤capThreshold L D η i}:=by
      simp only [ofPred_forall];exact MeasurableSet.iInter fun i=>measurableSet_le (measurable_pi_apply _) measurable_const
    exact m1.inter (((Measurable.of_eval (fun _=>measurable_pi_apply _)) ma).inter
      ((Measurable.of_eval (fun _=>measurable_pi_apply _)) mb))
  exact (equal_borel_pinned_monitors law law' (add_nonneg (add_nonneg hL hS) hL) s hs E me 0 e).trans
    (shifted_marked_cap_event (state_stationary law' hidden) L S D η e l r A B ma mb)
#print axioms marked_pinned_white_cap
end KiwiLean.R007.Gaussian
