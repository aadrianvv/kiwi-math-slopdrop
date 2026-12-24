
import KiwiLean.R404.Dec23CoarseOneArmEnvelope
import KiwiLean.R404.Dec23NolinQualifiedWordRanges
/-! Final physical local-window supplier. The critical one-arm input
is two-sided order only; an exact sharp disk limit is a corollary.
All word constants and admissible starting scales may vary with the
word, and the six-arm exponent stays any beta below 11/12. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem physical_windows_from_critical_orders {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){ε β:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w)(b0:0<β)(b1:β<11/12)
    {a U₀:ℝ}(ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤U₀):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  obtain ⟨N,G,N1,words⟩:=high_start_of_nolin_words four six
  obtain ⟨⟨U,U1,box⟩,⟨V,V0,h6⟩⟩:=actual_arms_from_high_starts disks raw N1 words b0 b1
  obtain ⟨M,C,M0,Cp,russo⟩:=square_russo_of_onearm_order ap one U U1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp russo box
  have keep (p:Icc (0:ℝ) 1)(t:ℕ)(small:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b):
      NoEarlier ε p t:=(good p t small).shrink le_rfl (Nat.le_succ _)
  exact ⟨b,bp,⟨U,U1,fun k kp p small=>box k kp p (keep p k small) 0⟩,V,V0,
    fun z s t sp st p small=>h6 z s t sp st p (keep p t small)⟩

theorem physical_windows_from_disk_limit {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){ε β:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w)(b0:0<β)(b1:β<11/12){c:ℝ}(hc:0<c)
    (lim:Tendsto (fun u:ℝ=>u^armExponent*diskProb u) atTop (𝓝 c)):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  apply physical_windows_from_critical_orders disks raw eps four six b0 b1 (half_pos hc) (U₀:=c+1)
  filter_upwards [lim.eventually (eventually_gt_nhds (half_lt_self hc)),lim.eventually (eventually_lt_nhds (lt_add_one c))] with u hu hb
  exact ⟨hu.le,hb.le⟩

#print axioms physical_windows_from_critical_orders
#print axioms physical_windows_from_disk_limit
end KiwiLean.R404.Triangular.Nolin