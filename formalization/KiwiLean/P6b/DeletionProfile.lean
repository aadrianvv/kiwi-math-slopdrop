import KiwiLean.P6b.DeletionBranch
import KiwiLean.P6b.DeletionGraph
import KiwiLean.P6b.DeletionTransfer
import KiwiLean.P6b.EntropySecant

/-! P6b §3. Apply the real P6a entropy branch and rewrite the limiting
factor as the log-secant exponential. Only the original/final comparison
is needed for two deletions. -/
namespace KiwiLean.P6b.Deletion
open Filter KiwiLean.P6a
open scoped Topology
noncomputable section

def graphB (t : ℕ) (H : ℝ → ℝ) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :=
  normalizer (prefactor t) H ((t : ℝ)/2) (Fintype.card V) (density G)

variable {H : ℝ → ℝ} {t : ℕ} {p z z' : ℝ}

theorem profile_factor (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (z : ℝ) :
    deletionFactor H (entropySlope t p) p z =
      deletionMultiplier (largeMass t p) (smallMass t p) z := by
  obtain ⟨hb,hba,_,hm,hq⟩ := mass_equations ht hl hu
  have hh : H p = -((t : ℝ)*largeMass t p*Real.log (largeMass t p) +
      smallMass t p*Real.log (smallMass t p)) := by
    rw [profile_on_branch h ht hl hu]
    ring
  have hd : -2*entropySlope t p = slope (largeMass t p) (smallMass t p) :=
    slope_identity ht hl hu
  rw [← deletion_normalizer_profile hb hba hm hq hh hd z]
  unfold deletionFactor
  congr 1
  ring

private theorem from_ratios {A B U W : ℕ → ℝ} {D : ℝ}
    (hD : 0 < D) (hr : Tendsto (fun i ↦ A i/B i) atTop (𝓝 D))
    (ha : ∀ᶠ i in atTop, 0 < A i) (hw : ∀ᶠ i in atTop, 0 < W i)
    (hproj : ∀ᶠ i in atTop, U i ≤ W i) (hrec : RecordComparison U W A B) :
    D ≤ liminf (fun i ↦ U i/W i) atTop := by
  apply volume_liminf hr _ hrec hproj
  filter_upwards [ha,hw,hr.eventually (lt_mem_nhds hD)] with i hi hwi hri
  exact ⟨hi,(div_pos_iff_of_pos_left hi).mp hri,hwi⟩

variable {V : ℕ → Type} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]

theorem graphB_pos (H : ℝ → ℝ) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 p)) :
    ∀ᶠ i in atTop, 0 < graphB t H (G i) := by
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hx.eventually (lt_mem_nhds hl),hx.eventually (gt_mem_nhds hu)] with i hi hlo hhi
  exact mul_pos (mul_pos (prefactor_pos ht hlo hhi) (Real.rpow_pos_of_pos hi _)) (Real.exp_pos _)

variable [∀ i, DecidableEq (V i)] (u : ∀ i, V i)
    [∀ i, DecidableRel (dropVertex (G i) (u i)).Adj]

theorem graphB_ratio_one
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 p))
    (hz : Tendsto (fun i ↦ (closedNondegree (G i) (u i) : ℝ)/Fintype.card (V i))
      atTop (𝓝 z)) :
    Tendsto (fun i ↦ graphB t H (G i) / graphB t H (dropVertex (G i) (u i)))
      atTop (𝓝 (deletionMultiplier (largeMass t p) (smallMass t p) z)) := by
  have hh := normalizer_delete G u (α := (t : ℝ)/2)
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu).ne'
    (profile_strict h ht hl hu) hn hx hz
  rw [profile_factor h ht hl hu z] at hh
  exact hh

theorem profile_volume_one {U W : ℕ → ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 p))
    (hz : Tendsto (fun i ↦ (closedNondegree (G i) (u i) : ℝ)/Fintype.card (V i))
      atTop (𝓝 z))
    (hw : ∀ᶠ i in atTop, 0 < W i) (hproj : ∀ᶠ i in atTop, U i ≤ W i)
    (hrec : RecordComparison U W (fun i ↦ graphB t H (G i))
      (fun i ↦ graphB t H (dropVertex (G i) (u i)))) :
    deletionMultiplier (largeMass t p) (smallMass t p) z ≤ liminf (fun i ↦ U i/W i) atTop := by
  exact from_ratios (Real.exp_pos _)
    (graphB_ratio_one G u h ht hl hu hn hx hz)
    (graphB_pos G H ht hl hu hn hx) hw hproj hrec

theorem graphB_ratio_two (v : ∀ i, Rest (u i))
    [∀ i, DecidableRel (dropVertex (dropVertex (G i) (u i)) (v i)).Adj]
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 p))
    (hz : Tendsto (fun i ↦ (closedNondegree (G i) (u i) : ℝ)/Fintype.card (V i))
      atTop (𝓝 z))
    (hz' : Tendsto (fun i ↦ (closedNondegree (G i) (v i).val : ℝ)/Fintype.card (V i))
      atTop (𝓝 z')) :
    Tendsto (fun i ↦ graphB t H (G i) / graphB t H (dropVertex (dropVertex (G i) (u i)) (v i)))
      atTop (𝓝 (deletionMultiplier (largeMass t p) (smallMass t p) z *
      deletionMultiplier (largeMass t p) (smallMass t p) z')) := by
  have hh := normalizer_delete_two G u v (α := (t : ℝ)/2)
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu).ne'
    (profile_strict h ht hl hu) hn hx hz hz'
  rw [profile_factor h ht hl hu z,profile_factor h ht hl hu z'] at hh
  exact hh

theorem profile_volume_two (v : ∀ i, Rest (u i))
    [∀ i, DecidableRel (dropVertex (dropVertex (G i) (u i)) (v i)).Adj] {U W : ℕ → ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hx : Tendsto (fun i ↦ density (G i)) atTop (𝓝 p))
    (hz : Tendsto (fun i ↦ (closedNondegree (G i) (u i) : ℝ)/Fintype.card (V i))
      atTop (𝓝 z))
    (hz' : Tendsto (fun i ↦ (closedNondegree (G i) (v i).val : ℝ)/Fintype.card (V i))
      atTop (𝓝 z'))
    (hw : ∀ᶠ i in atTop, 0 < W i) (hproj : ∀ᶠ i in atTop, U i ≤ W i)
    (hrec : RecordComparison U W (fun i ↦ graphB t H (G i))
      (fun i ↦ graphB t H (dropVertex (dropVertex (G i) (u i)) (v i)))) :
    deletionMultiplier (largeMass t p) (smallMass t p) z *
      deletionMultiplier (largeMass t p) (smallMass t p) z' ≤ liminf (fun i ↦ U i/W i) atTop := by
  exact from_ratios (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (graphB_ratio_two G u v h ht hl hu hn hx hz hz')
    (graphB_pos G H ht hl hu hn hx) hw hproj hrec

#print axioms graphB_ratio_one
#print axioms graphB_ratio_two
#print axioms profile_volume_one
#print axioms profile_volume_two
end
end KiwiLean.P6b.Deletion
