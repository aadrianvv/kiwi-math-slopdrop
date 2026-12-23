import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Set.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! S0006: quantitative distance from every compact convex competitor.
Axial reflection and vertical segments replace the Brunn–Minkowski invocation
in the manuscript. This argument applies to any compact reflection-invariant
body with the two peak-band volume inequalities. -/
namespace KiwiLean.S0006
open Set MeasureTheory
open scoped symmDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasureSpace F] [BorelSpace F]
  [SigmaFinite (volume : Measure F)] [IsFiniteMeasureOnCompacts (volume : Measure F)]

private def flipAxis (p : ℝ × F) : ℝ × F := (-p.1,p.2)

omit [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F] [SigmaFinite (volume : Measure F)] [IsFiniteMeasureOnCompacts (volume : Measure F)] in
private theorem continuous_flipAxis : Continuous (flipAxis : ℝ × F → ℝ × F) :=
  continuous_fst.neg.prodMk continuous_snd

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [BorelSpace F] [IsFiniteMeasureOnCompacts (volume : Measure F)] in
private theorem flipAxis_measurePreserving : MeasurePreserving (flipAxis : ℝ × F → ℝ × F) volume volume := by
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure F))

noncomputable def peakBand (h : ℝ) : Set (ℝ × F) :=
  Prod.fst ⁻¹' Icc ((9/10:ℝ)*h) ((11/10:ℝ)*h)

noncomputable def waistBand (h : ℝ) : Set (ℝ × F) :=
  Prod.fst ⁻¹' Icc (-h/2) (h/2)

/-- The positive peak band retains ≥V/3, and the central band has ≤V/3.
Then relative symmetric difference from every compact convex D is ≥1/10.
This conclusion uses only volumes, symmetry, convexity and exact product
measure, not any unformalized Brunn--Minkowski inequality. -/
theorem distance_from_convex (T D : Set (ℝ × F)) (h : ℝ) (hh : 0 < h)
    (hcT : IsCompact T) (hcD : IsCompact D) (hD : Convex ℝ D)
    (hs : ∀ p ∈ T, (-p.1,p.2) ∈ T)
    (hV : 0 < volume.real T)
    (hpeak : volume.real T / 3 ≤ volume.real (T ∩ peakBand h))
    (hwaist : volume.real (T ∩ waistBand h) ≤ volume.real T / 3) :
    volume.real T / 10 ≤ volume.real (T ∆ D) := by
  by_contra! hsmall
  let A := T ∩ peakBand (F := F) h
  let B := (A ∩ D) ∩ flipAxis ⁻¹' D
  let Y : Set F := Prod.snd '' B
  have hAcompact : IsCompact A := hcT.inter_right (isClosed_Icc.preimage continuous_fst)
  have hBcompact : IsCompact B := (hAcompact.inter_right hcD.isClosed).inter_right
    (hcD.isClosed.preimage continuous_flipAxis)
  have hYcompact : IsCompact Y := hBcompact.image continuous_snd
  have hTfin : volume T ≠ ⊤ := hcT.measure_lt_top.ne
  have hDfin : volume D ≠ ⊤ := hcD.measure_lt_top.ne
  have hTDfin : volume (T \ D) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hTfin
  have hDTfin : volume (D \ T) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hDfin
  have hsymmfin : volume (T ∆ D) ≠ ⊤ := measure_ne_top_of_subset
    (show T ∆ D ⊆ T ∪ D by intro p hp; exact hp.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    (hcT.union hcD).measure_lt_top.ne
  have hLoss₁ : volume.real (T \ D) < volume.real T / 10 :=
    (measureReal_mono (show T \ D ⊆ T ∆ D from fun _ hp => Or.inl hp) hsymmfin).trans_lt hsmall
  have hLoss₂ : volume.real (D \ T) < volume.real T / 10 :=
    (measureReal_mono (show D \ T ⊆ T ∆ D from fun _ hp => Or.inr hp) hsymmfin).trans_lt hsmall
  have hrmeas : MeasurableSet (T \ D) := hcT.isClosed.measurableSet.diff hcD.isClosed.measurableSet
  have href : volume (flipAxis ⁻¹' (T \ D)) = volume (T \ D) := by
    calc
      _ = Measure.map flipAxis volume (T \ D) := (Measure.map_apply flipAxis_measurePreserving.measurable hrmeas).symm
      _ = _ := by rw [flipAxis_measurePreserving.map_eq]
  have hrefFin : volume (flipAxis ⁻¹' (T \ D)) ≠ ⊤ := by rwa [href]
  have hbigUnionFin : volume (B ∪ ((T \ D) ∪ flipAxis ⁻¹' (T \ D))) ≠ ⊤ :=
    measure_union_ne_top hBcompact.measure_lt_top.ne (measure_union_ne_top hTDfin hrefFin)
  have hcover : A ⊆ B ∪ ((T \ D) ∪ flipAxis ⁻¹' (T \ D)) := by
    intro p hp
    by_cases hd : p ∈ D
    · by_cases hr : flipAxis p ∈ D
      · exact Or.inl ⟨⟨hp,hd⟩,hr⟩
      · exact Or.inr (Or.inr ⟨hs p hp.1,hr⟩)
    · exact Or.inr (Or.inl ⟨hp.1,hd⟩)
  have hBref : volume.real (flipAxis ⁻¹' (T \ D)) = volume.real (T \ D) := by
    simp only [measureReal_def, href]
  have hBmass : (2/15:ℝ)*volume.real T < volume.real B := by
    have h₁ := measureReal_mono hcover hbigUnionFin
    have h₂ := measureReal_union_le (μ := (volume : Measure (ℝ × F))) B ((T \ D) ∪ flipAxis ⁻¹' (T \ D))
    have h₃ := measureReal_union_le (μ := (volume : Measure (ℝ × F))) (T \ D) (flipAxis ⁻¹' (T \ D))
    linarith
  let I := Icc ((9/10:ℝ)*h) ((11/10:ℝ)*h)
  let J := Icc (-h/2) (h/2)
  have hBsubset : B ⊆ I ×ˢ Y := by
    intro p hp
    exact ⟨hp.1.1.2, ⟨p,hp,rfl⟩⟩
  have hI : (volume : Measure ℝ).real I = h/5 := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hJ : (volume : Measure ℝ).real J = h := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hIYcompact : IsCompact (I ×ˢ Y) := isCompact_Icc.prod hYcompact
  have hrect : volume.real B ≤ (h/5)* (volume : Measure F).real Y := by
    have ht := measureReal_mono (μ := (volume : Measure (ℝ × F))) hBsubset hIYcompact.measure_lt_top.ne
    change volume.real B ≤ ((volume : Measure ℝ).prod (volume : Measure F)).real (I ×ˢ Y) at ht
    rwa [measureReal_prod_prod, hI] at ht
  have htrans : J ×ˢ Y ⊆ D := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    obtain ⟨⟨z,w⟩, hp, rfl⟩ := hy
    have hz : (9/10:ℝ)*h ≤ z := hp.1.1.2.1
    have hzpos : 0 < z := by linarith
    have hD₁ : (z,w) ∈ D := hp.1.2
    have hD₂ : (-z,w) ∈ D := hp.2
    have ht₁ : -h/2 ≤ t := ht.1
    have ht₂ : t ≤ h/2 := ht.2
    let a := (z+t)/(2*z)
    let b := (z-t)/(2*z)
    have ha : 0 ≤ a := by dsimp [a]; exact div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := by dsimp [b]; exact div_nonneg (by linarith) (by positivity)
    have hab : a+b=1 := by dsimp [a,b]; field_simp [hzpos.ne']; ring
    have hc := hD hD₁ hD₂ ha hb hab
    have heq : a • (z,w) + b • (-z,w) = (t,w) := by
      ext
      · change a*z+b*(-z)=t
        dsimp [a,b]; field_simp; ring
      · change a • w + b • w = w
        rw [← add_smul, hab, one_smul]
    rwa [heq] at hc
  have hcentralCover : J ×ˢ Y ⊆ (D \ T) ∪ (T ∩ waistBand h) := by
    intro p hp
    by_cases hpt : p ∈ T
    · exact Or.inr ⟨hpt,hp.1⟩
    · exact Or.inl ⟨htrans hp,hpt⟩
  have hcentralFin : volume ((D \ T) ∪ (T ∩ waistBand h)) ≠ ⊤ :=
    measure_union_ne_top hDTfin (measure_ne_top_of_subset inter_subset_left hTfin)
  have hcentral := measureReal_mono hcentralCover hcentralFin
  change ((volume : Measure ℝ).prod (volume : Measure F)).real (J ×ˢ Y) ≤ _ at hcentral
  rw [measureReal_prod_prod, hJ] at hcentral
  have hcentral' := measureReal_union_le (μ := (volume : Measure (ℝ × F))) (D \ T) (T ∩ waistBand h)
  linarith

end KiwiLean.S0006
