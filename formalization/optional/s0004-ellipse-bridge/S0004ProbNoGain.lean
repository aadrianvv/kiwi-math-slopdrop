import S0004ProbDirectionalCore
import StrictTransfer

/-! True directional equality forces an actual affine reflection of the body,
without any mixed-volume equality classification or prior rigidity theorem. -/
namespace KiwiLean.S0004.Chords
open Set Filter MeasureTheory
open scoped Topology
open KiwiLean.S0004.IID
noncomputable section

/-- Every curved compact body now has the true (not surrogate) directional
monotonicity comparison as the consequence of the Gaussian/iid source lane. -/
theorem iid_centered {m:ℕ} (hm:0<m) (K:CartBody) (hv:volume (K:Set Cart)≠0) :
    polygonProb (m+2) (K:Set Cart)≤polygonProb (m+2) (centered K:Set Cart) := by
  have ha:=area_centered K
  have h₀:volume (slab (domain K) (upper K) (negLower K) 0)≠0:=by rwa [←centered_eq_slab,ha]
  have hf:volume (slab (domain K) (upper K) (negLower K) 0)≠⊤:=by rw [←centered_eq_slab,ha]; exact K.isCompact.measure_ne_top
  simpa only [slab_original,←centered_eq_slab] using iid_steiner (domain_convex K) (domain_compact K).measurableSet
    (upper_measurable K) (negLower_measurable K) (upper_concave K) (negLower_concave K) hm
    (t:=1) (by constructor <;> norm_num) h₀ hf

/-- The area and interior hypotheses are properties of the actual body;
non-increase is the inequality available at a compact-class maximizer. -/
theorem no_gain_gives_affine_reflection (k:ℕ) (K:CartBody) (hk:volume (K:Set Cart)≠0)
    (hmax : polygonProb (k+4) (centered K:Set Cart)≤polygonProb (k+4) (K:Set Cart)) :
    ∃ a b:ℝ,oblique a b '' (K:Set Cart)=(K:Set Cart) := by
  let H:=upper K; let J:=negLower K
  have hI:=positive_volume_has_interior K hk
  have hlt : leftEnd K<rightEnd K := by
    obtain ⟨p,hp⟩:=hI
    exact (interior_fst hp).1.trans (interior_fst hp).2
  have inside : interior (domain K)=Ioo (leftEnd K) (rightEnd K) := by rw [domain_eq,interior_Icc]
  have width : ∀q∈interior (domain K),0<H q+J q:=fun q hq=>width_positive_inside K hI (inside ▸ hq)
  have hzero : volume (slab (domain K) H J 0)≠0 := by rw [←centered_eq_slab,area_centered]; exact hk
  have hfin : volume (slab (domain K) H J 0)≠⊤ := by rw [←centered_eq_slab,area_centered]; exact K.isCompact.measure_ne_top
  have tests : ∀a∈Ioo (leftEnd K) (rightEnd K),∀s∈Ioo (leftEnd K) (rightEnd K),
      ∀b∈Ioo (leftEnd K) (rightEnd K),a<s→s<b→midChord H J s=chordLine a b (midChord H J a) (midChord H J b) s := by
    intro a ha s hs b hb has hsb
    by_contra hn
    have hbend:bend H J a s b≠0:=sub_ne_zero.mpr hn
    have ht:=iid_steiner_strict k (domain_convex K) (domain_compact K).measurableSet (upper_measurable K)
      (negLower_measurable K) (upper_concave K) (negLower_concave K) width (inside.symm ▸ ha) (inside.symm ▸ hb) has hsb hbend hzero hfin
    change polygonProb (k+4) (slab (domain K) (upper K) (negLower K) 1)<polygonProb (k+4) (slab (domain K) (upper K) (negLower K) 0) at ht
    rw [slab_original,←centered_eq_slab] at ht
    exact hmax.not_gt ht
  obtain ⟨a,b,hab⟩:=affine_of_no_bend hlt (midChord H J) tests
  exact ⟨a,b,oblique_preserves K hI a b hab⟩

#print axioms iid_centered
#print axioms no_gain_gives_affine_reflection
end
end KiwiLean.S0004.Chords
