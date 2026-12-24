import KiwiLean.R404.TriangularLowerRepresentative

/-! R404: prepare actual distinct above-crossing grid boxes and apply
the verified product/Chernoff estimate conditional on the literal
lower-representative event. Only the three ordinary RSW trial
probabilities are inputs. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular.RectangleCrossing

variable {s t : ℕ}

structure PreparedStrip (r : RectangleCrossing s) (C : StripColumns s t) (i : Fin C.size) where
  peak : Site
  grid : GridBox (4*s) t
  grid_index : grid.val.1 = C.index i
  peak_mem : peak ∈ r.vertices
  peak_column : |peak.1-stripColumn t (C.index i)| ≤ 2*(t : ℤ)
  center_near : latticeDist peak (gridCenter t grid.val) ≤ 5*t
  crossing_leaves_large_box : ∃ a ∈ r.vertices, a ∉ boxAround peak (11*t)
  box_fresh : boxAround (gridCenter t grid.val) t ⊆ r.freshMask C i

def prepareStrip (r : RectangleCrossing s) {t : ℕ} (ht : 0 < t) (hlarge : 480*t ≤ s)
    (C : StripColumns s t) (i : Fin C.size) : PreparedStrip r C i := Classical.choice (by
  let col := stripColumn t (C.index i)
  have hlo : (s : ℤ) ≤ col := by have h := (C.middle i).1; omega
  have hhi : col ≤ 2*(s : ℤ) := by have h := (C.middle i).2; omega
  have hPeak := exists_strip_peak r.path r.edge (r.left.symm ▸ hlo) (r.right.symm ▸ hhi) t
  obtain ⟨a,ha,haCol,hmax⟩ := hPeak
  let j : Site := (C.index i,aboveGridIndex t a.2)
  let z := gridCenter t j
  have hzcol : z.1 = col := rfl
  have hzy := aboveGridIndex_bounds ht a.2
  have hz₀ : a.2+2*(t : ℤ) ≤ z.2 := hzy.1
  have hz₁ : z.2 < a.2+5*(t : ℤ) := hzy.2
  obtain ⟨haLo,haHi⟩ := abs_le.mp haCol
  have har : a ∈ attachmentRectangle s := by obtain ⟨k,rfl⟩ := ha; exact r.inside k
  have haY₁ : -(3*(s : ℤ)) ≤ a.2 := har.2.1
  have haY₂ : a.2 ≤ 3*(s : ℤ) := har.2.2
  have helig : GridEligible (4*s) t j := by
    intro x hx
    rw [boxAround_eq_prod] at hx
    have hxh : z.1-(t : ℤ) ≤ x.1 ∧ x.1 ≤ z.1+t := hx.1
    have hxv : z.2-(t : ℤ) ≤ x.2 ∧ x.2 ≤ z.2+t := hx.2
    change 4*s ≤ 8*max x.1.natAbs x.2.natAbs ∧ 8*max x.1.natAbs x.2.natAbs ≤ 7*(4*s)
    omega
  have hclose : latticeDist a z ≤ 5*t := by
    change max (z.1-a.1).natAbs (z.2-a.2).natAbs ≤ 5*t
    omega
  have hout : ∃ w ∈ r.vertices, w ∉ boxAround a (11*t) := by
    refine ⟨r.path 0,⟨0,rfl⟩,?_⟩
    rw [boxAround_eq_prod]
    intro h
    have hh : a.1-(11*(t : ℤ)) ≤ (r.path 0).1 := by exact_mod_cast h.1.1
    have hmid : 5*(s : ℤ) ≤ 4*col := (C.middle i).1
    rw [r.left] at hh
    omega
  have hclear : ∀ P : Plane, |P.1-(z.1 : ℝ)| ≤ t → (z.2 : ℝ)-t ≤ P.2 → P ∉ finitePathTrace r.path := by
    intro P hP₁ hP₂ hP
    rw [hzcol] at hP₁
    have hle := trace_height_le_strip_peak r.path r.edge ht col a.2 hmax hP hP₁
    have hY : (a.2 : ℝ)+2*(t : ℝ) ≤ z.2 := by exact_mod_cast hz₀
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    linarith
  have hfresh : boxAround z t ⊆ r.freshMask C i := by
    have hx := box_subset_aboveCrossing_of_upward_clear r.path t z (3*(s : ℝ)) hclear
    rwa [hzcol] at hx
  exact ⟨⟨a,⟨j,helig⟩,rfl,ha,haCol,hclose,hout,hfresh⟩⟩)

theorem prepareStrip_grid_injective (r : RectangleCrossing s) {t : ℕ} (ht : 0 < t)
    (hlarge : 480*t ≤ s) (C : StripColumns s t) :
    Function.Injective (fun i => (r.prepareStrip ht hlarge C i).grid) := by
  intro i j h
  by_contra hn
  have hp := C.spacing hn
  have he := congrArg (fun b : GridBox (4*s) t => b.val.1) h
  rw [(r.prepareStrip ht hlarge C i).grid_index,(r.prepareStrip ht hlarge C j).grid_index] at he
  rw [he,sub_self,abs_zero] at hp
  omega

def preparedTrials (r : RectangleCrossing s) {t : ℕ} (ht : 0 < t) (hlarge : 480*t ≤ s)
    (C : StripColumns s t) (i : Fin C.size) : Set (r.freshMask C i → Bool) :=
  freshAttachmentEvent r.path t (stripColumn t (C.index i)) (3*(s : ℝ))
    (gridCenter t (r.prepareStrip ht hlarge C i).grid.val)

abbrev preparedTrialDomain (r : RectangleCrossing s) {t : ℕ} (ht : 0 < t) (hlarge : 480*t ≤ s)
    (C : StripColumns s t) (i : Fin C.size) :=
  stripTrialDomain t (stripColumn t (C.index i)) (r.prepareStrip ht hlarge C i).peak

/-- FISHER's exponential lower-tail bound for a single actual lower
representative, multiplied by its probability. Each strip has the
three explicitly typed ordinary RSW event lower bounds. -/
theorem weighted_representative_trial_failure (r : RectangleCrossing s)
    {t : ℕ} (ht : 20 ≤ t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (p : Set.Icc (0 : ℝ) 1) {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hs : ∀ i, c₁ ≤ (colorsOnLaw (r.preparedTrialDomain (by omega : 0 < t) hlarge C i) p).real
      (smallCircuitTrial (r.preparedTrialDomain (by omega : 0 < t) hlarge C i)
        (gridCenter t (r.prepareStrip (by omega : 0 < t) hlarge C i).grid.val) t))
    (hl : ∀ i, c₂ ≤ (colorsOnLaw (r.preparedTrialDomain (by omega : 0 < t) hlarge C i) p).real
      (largeCircuitTrial (r.preparedTrialDomain (by omega : 0 < t) hlarge C i)
        (r.prepareStrip (by omega : 0 < t) hlarge C i).peak t))
    (hb : ∀ i, c₃ ≤ (colorsOnLaw (r.preparedTrialDomain (by omega : 0 < t) hlarge C i) p).real
      (bridgeWalkTrial (r.preparedTrialDomain (by omega : 0 < t) hlarge C i)
        (r.prepareStrip (by omega : 0 < t) hlarge C i).peak
        (gridCenter t (r.prepareStrip (by omega : 0 < t) hlarge C i).grid.val) t)) :
    (siteLaw p).real (r.representativeEvent ∩
      {ω | trialCount (freshTrialEvent (r.freshMask C) (r.preparedTrials (by omega : 0 < t) hlarge C)) ω ≤
        (c₁*c₂*c₃/2)*(C.size : ℝ)}) ≤
      (siteLaw p).real r.representativeEvent *
        Real.exp (-(attachmentRate*(c₁*c₂*c₃)*(C.size : ℝ))) := by
  have ht' : 0 < t := by omega
  obtain ⟨T,hT,h⟩ := r.exists_exteriorTrialRecord_eq_representative C ht' hlarge
  have hProb (i) : c₁*c₂*c₃ ≤ (colorsOnLaw (r.freshMask C i) p).real (r.preparedTrials ht' hlarge C i) := by
    let W := r.prepareStrip ht' hlarge C i
    have hF : boxAround (gridCenter t W.grid.val) t ⊆
        aboveCrossing r.path t (stripColumn t (C.index i)) (3*(s : ℝ)) := W.box_fresh
    exact freshAttachment_lower_of_three_RSW_tests (Nat.succ_pos _) r.path r.edge ht
      (stripColumn t (C.index i)) (3*(s : ℝ)) W.peak (gridCenter t W.grid.val)
      W.peak_mem W.peak_column W.center_near W.crossing_leaves_large_box hF p
      h₁ h₂ h₃ (hs i) (hl i) (hb i)
  have h' := conditional_freshTrial_lower_tail p (r.freshMask C) (r.freshMask_disjoint C ht')
    hT (r.preparedTrials ht' hlarge C)
    (fun _ => measurableSet_freshAttachmentEvent ..) hProb
  rw [h] at h'
  simpa only [Fintype.card_fin] using h'

#print axioms prepareStrip
#print axioms weighted_representative_trial_failure

end KiwiLean.R404.Triangular.RectangleCrossing
