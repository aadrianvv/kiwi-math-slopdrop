import KiwiLean.R404.Dec23PaperArmOrders
import KiwiLean.R404.Dec23FacedCircles
import KiwiLean.R404.Dec23NolinCharacteristicWindow
/-! Raw asymptotic statements from DGLZ (1.6) and Lemma 2.6(3)
suffice, without assuming any finite-radius constants or nearcritical
disk comparison. Any strict six-arm exponent below 35/12 is available. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

theorem four_six_from_literal_papers {D:ℝ→Set Site} {b:ℝ}
    (rim:PhysicalArm.FacedCircles D b) (paper:PaperArmUpper D)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (near:NearLength L u₀ a G)
    {β:ℝ} (bp:0<β) (b1:β<11/12) :
    ∃e:ℝ,0<e ∧ (∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|Pivotal.FourBox ω 0 t}≤U*(t:ℝ)^(-(5/4:ℝ))) ∧
    (∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β)) := by
  have masks:=PhysicalArm.masks_of_faced_circles rim
  obtain ⟨C,V,P⟩:=disk_powers_of_paper masks.error_nonneg paper bp b1
  exact windows_from_two_papers masks P near

#print axioms disk_powers_of_paper
#print axioms four_six_from_literal_papers
end KiwiLean.R404.Triangular.Nolin
