import S0004ProbNormalization
import S0004ProbNoGain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Global end-to-end composition on actual convex bodies. The public
statement quantifies over original compact convex bodies of positive area.
Its probability is the actual iid convex-independence law, and the ellipse
witness is a concrete invertible area-preserving affine map to an equal-area
disk. No unnamed AF, convex-position transfer, equality, isotropic or compactness
hypothesis is given to the final theorem. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped Topology ENNReal RealInnerProductSpace
open KiwiLean.S0004.IID
noncomputable section

/-- At every windowed maximum the actual physical strict theorem supplies
an affine oblique symmetry in *each* chosen orthonormal chart. -/
theorem class_max_reflection {R:ℝ} (k:ℕ) (K:PlanBody) (ha:0<bodyVolume K) (hK:(K:Set Plan)⊆closedBall 0 R)
    (hm:∀B∈compactClass R (bodyVolume K),polyMass (k+4) B≤polyMass (k+4) K) (e:Plan≃ₗᵢ[ℝ]Plan) :
    ∃ c d:ℝ,oblique c d '' (chartBody e K:Set Cart)=(chartBody e K:Set Cart) := by
  let S:=chartSteiner e K
  have hS:=chartSteiner_class e K hK
  have aS : bodyVolume S = bodyVolume K := hS.2
  have hs:0<bodyVolume S:=by rwa [aS]
  have hprob:polygonProb (k+4) (chartBody e S:Set Cart)≤polygonProb (k+4) (chartBody e K:Set Cart) :=
    (prob_le_iff_mass _ e hs hS.2.symm).mpr (hm S hS)
  rw [show chartBody e S=centered (chartBody e K) from chart_unchart _ _] at hprob
  have hp:volume (chartBody e K:Set Cart)≠0:=by rw [chart_volume]; intro hv; simp [bodyVolume,measureReal_def,hv] at ha
  exact no_gain_gives_affine_reflection k _ hp hprob

/-- Every single maximizer in the compact disk/window class, not just a
selected maximizer, can be sent by a literal unimodular affine map to a disk. -/
theorem window_max_is_ellipse {R:ℝ} (k:ℕ) (K:PlanBody) (ha:0<bodyVolume K) (hK:(K:Set Plan)⊆closedBall 0 R)
    (hm:∀B∈compactClass R (bodyVolume K),polyMass (k+4) B≤polyMass (k+4) K) : IsAreaEllipse K := by
  obtain ⟨P,hp,hmin⟩:=minimum_affine_frame K ha hK
  let B:=affImage P K
  have hB:(B:Set Plan)⊆closedBall 0 R:=by rintro _ ⟨x,hx,rfl⟩; exact hp.2 x hx
  have area:bodyVolume B=bodyVolume K:=congrArg ENNReal.toReal (affImage_volume hp.1 K)
  have hb:0<bodyVolume B:=by simpa only [area] using ha
  have hmax:∀C∈compactClass R (bodyVolume B),polyMass (k+4) C≤polyMass (k+4) B := by
    intro C hC
    rw [show polyMass (k+4) B=polyMass (k+4) K from polyMass_affImage _ _ hp.1]
    exact hm C (by simpa [area] using hC)
  have haxes (e:Plan≃ₗᵢ[ℝ]Plan) : ∀p∈B,chartReflect e p∈B := by
    obtain ⟨c,d,hcd⟩:=class_max_reflection k B hb hB hmax e
    exact minimizing_body_axis_symmetric K ha P hp hmin e c d hcd
  obtain ⟨v,hv,hvmax⟩:=B.isCompact.exists_isMaxOn B.nonempty continuous_norm.continuousOn
  let r:=‖v‖; let hr:0≤r:=norm_nonneg v
  have eq:B=diskBody r hr:=by
    apply SetLike.ext';apply subset_antisymm
    · intro p h; exact mem_closedBall_zero_iff.mpr (hvmax h)
    · change closedBall (0:Plan) r⊆(B:Set Plan)
      rw [←convexHull_sphere_eq_closedBall (0:Plan) hr]
      apply convexHull_min _ B.convex
      intro p hp; exact chart_reflections_span_sphere B haxes hv (mem_sphere_zero_iff_norm.mp hp).symm
  exact ⟨P,hp.1,eq.trans (radius_for_area K r hr (by simpa only [eq] using area))⟩

/-- All bodies, with no enclosing bound or normalization among the inputs. -/
theorem mass_le_disk (k:ℕ) (K:PlanBody) (ha:0<bodyVolume K) : polyMass (k+4) K≤polyMass (k+4) (sameAreaDisk K) := by
  obtain ⟨R,hR⟩:=K.isCompact.isBounded.subset_closedBall (0:Plan)
  obtain ⟨L,hL,hmax⟩:=compact_maximizer R K hR (event (k+4)) (euclid_event_measurable _)
  have aL : bodyVolume L = bodyVolume K := hL.2
  have hL0:0<bodyVolume L:=by rwa [aL]
  have hm:∀C∈compactClass R (bodyVolume L),polyMass (k+4) C≤polyMass (k+4) L := by
    intro C hC; exact hmax C (by simpa only [aL] using hC)
  obtain ⟨P,hp,he⟩:=window_max_is_ellipse k L hL0 hL.1 hm
  have d:sameAreaDisk L=sameAreaDisk K:=by simp only [sameAreaDisk,aL]
  calc polyMass (k+4) K≤polyMass (k+4) L := hmax K ⟨hR,rfl⟩
       _=polyMass (k+4) (affImage P L) := (polyMass_affImage _ _ hp).symm
       _=_ := by rw [he,d]

theorem mass_eq_disk_iff (k:ℕ) (K:PlanBody) (ha:0<bodyVolume K) : polyMass (k+4) K=polyMass (k+4) (sameAreaDisk K) ↔ IsAreaEllipse K := by
  constructor
  · intro he
    obtain ⟨R,hR⟩:=K.isCompact.isBounded.subset_closedBall (0:Plan)
    apply window_max_is_ellipse k K ha hR
    intro B hB
    have aB : bodyVolume B = bodyVolume K := hB.2
    have hb:0<bodyVolume B:=by rwa [aB]
    have h:=mass_le_disk k B hb
    have ed : sameAreaDisk B = sameAreaDisk K := by simp only [sameAreaDisk,aB]
    rw [he]; simpa only [ed] using h
  · rintro ⟨P,hp,hP⟩; rw [←hP,polyMass_affImage _ _ hp]

/-- Uniform iid planar samples of size n=k+4. The left body is arbitrary.
The right comparison is the round disk of the same area. Equality is exactly
an area-preserving affine image of this disk, with translation allowed. -/
theorem ellipse_maximizes_true_iid (k:ℕ) (K:PlanBody) (ha:0<bodyVolume K) (e:Plan≃ₗᵢ[ℝ]Plan) :
    polygonProb (k+4) (chartBody e K : Set Cart) ≤ polygonProb (k+4) (chartBody e (sameAreaDisk K) : Set Cart) ∧
    (polygonProb (k+4) (chartBody e K : Set Cart)=polygonProb (k+4) (chartBody e (sameAreaDisk K) : Set Cart) ↔
      ∃ (P : AffParam), |P.1.det|=1 ∧ affImage P K=sameAreaDisk K) := by
  let D:=sameAreaDisk K
  have hD:bodyVolume D=bodyVolume K:=disk_area_eq K
  have hd:0<bodyVolume D:=by simpa only [hD] using ha
  have f:=prob_le_iff_mass (k+4) e ha hD
  have g:=prob_le_iff_mass (k+4) e hd hD.symm
  refine ⟨f.mpr (mass_le_disk k K ha),?_⟩
  calc _ ↔ polyMass (k+4) K=polyMass (k+4) D := by
             constructor
             · intro h; exact le_antisymm (f.mp h.le) (g.mp h.ge)
             · intro h; exact le_antisymm (f.mpr h.le) (g.mpr h.ge)
       _ ↔ _ := mass_eq_disk_iff k K ha

#print axioms ellipse_maximizes_true_iid
end
end KiwiLean.S0004.Global
