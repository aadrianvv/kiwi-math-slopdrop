import KiwiLean.R191.GateStack
import KiwiLean.R191.GateCells
import KiwiLean.R191.GateBounds

/-!
# R191 lower bounds: positive-volume face gates in each small cap

Assemble the affine normalization, contracted cells, deterministic
stacking and almost-sure general position. One family of regions works
for every face dimension simultaneously.
-/

set_option autoImplicit false

open MeasureTheory AffineMap Module Finset
open scoped ENNReal Classical

namespace KiwiLean.R191

/-- An occupied small cap gives a two-tip local witness for every face count. -/
theorem exists_face_gate_pack {d : ℕ} (hd : 2 ≤ d) {K C : Set (Ambient d)}
    (hK : IsCompact K) (hc : Convex ℝ K) (hvol : volume K = 1) {m : ℕ}
    (hC : C ∈ smallCaps volume K (ENNReal.ofReal (2/((m:ℝ)+1))))
    (hmass : volume.real C = 2/((m:ℝ)+1)) (hsmall : 2/((m:ℝ)+1) < (1/2:ℝ)^d) :
    ∃ P : GatePack (volume.restrict K) C d (gateMass d / ((m:ℝ)+1)),
      ∀ i : ℕ, i < d → P.Gap (hullFaceCount i) m := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hconv := convex_smallCaps hc hC
  have hcomp : IsCompact C := by
    obtain ⟨_,l,a,e⟩ := hC
    rw [e]
    exact hK.inter_right (isClosed_le continuous_const l.continuous)
  obtain ⟨b,hb⟩ := exists_cap_frame_bounds hK hc hvol hC
    (by rw [hmass]; positivity) (hmass.trans_lt hsmall)
  obtain ⟨q⟩ := exists_gate_chart (by omega) hconv hb
  obtain ⟨P,hgate,hplus,hminus⟩ :=
    q.exists_pack hK hconv hcomp (smallCaps_subset hC) (by positivity) hmass
  refine ⟨P,fun i hi => ?_⟩
  have hy : ∀ᵐ z ∂(volume.restrict K).prod (iid (volume.restrict K) m), Set.range z.2 ⊆ K :=
    Measure.quasiMeasurePreserving_snd.ae (ae_iid_range_subset hK.measurableSet m)
  have hgp := ae_addOne_position volume K
    (by rw [finrank_euclideanSpace_fin]; omega) m
  unfold GatePack.Gap
  filter_upwards [hy,hgp] with z hys hg
  intro hocc hx w hw
  obtain ⟨g,hm,hsub,hout⟩ := P.occupied_points hocc
  have hinj : Function.Injective g := by
    intro j k he
    by_contra hn
    exact Set.disjoint_left.mp (P.gate_disjoint hn) (hm j) (he.symm ▸ hm k)
  let S := univ.image z.2
  have he : (↑S : Set (Ambient d)) = Set.range z.2 := by simp [S]
  have hs : ∀ j, g j ∈ S := fun j => by
    change g j ∈ (↑S : Set (Ambient d))
    rw [he]
    exact hsub ⟨j,rfl⟩
  have hS (y : Ambient d) (hy : y ∈ S) : y ∈ Set.range z.2 := he ▸
    (show y ∈ (↑S : Set (Ambient d)) from hy)
  rw [← he]
  refine GateChart.stack_gap hd hi g hinj hs (fun y hy => hys (hS y hy))
    (fun y hy => hout y (hS y hy)) (fun j => hgate j _ (hm j))
    (P.plus_sub hx) (P.minus_sub hw) (hplus _ hx) (hminus _ hw) ?_ ?_
  · simpa [S] using hg.2.1
  · convert hg.2.2 using 1
    unfold S
    congr 3 <;> exact Subsingleton.elim _ _

#print axioms exists_face_gate_pack

end KiwiLean.R191
