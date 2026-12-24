import S0004ProbScore

/-! Companion to the global comparison: an iff for equality at a single
Steiner step, spelling out chord midpoints on *all* of the true projection,
including flat end faces. -/
namespace KiwiLean.S0004.Chords
open Set Filter MeasureTheory
open KiwiLean.S0004.IID KiwiLean.S0004.Global
noncomputable section

lemma positive_volume_has_interior (K : CartBody) (hk : volume (K:Set Cart)≠0) :
    (interior (K:Set Cart)).Nonempty := by
  let _ : (volume : Measure Cart).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  by_contra ht
  have he:interior (K:Set Cart)=∅:=not_nonempty_iff_eq_empty.mp ht
  exact hk (measure_mono_null (fun x hx=>show x∈frontier (K:Set Cart) from ⟨subset_closure hx,by simp [he]⟩)
    (K.convex.addHaar_frontier volume))

lemma midpoint_of_oblique (K:CartBody) (a b:ℝ) (H:oblique a b '' (K:Set Cart)=(K:Set Cart)) :
    ∀ x∈domain K,midChord (upper K) (negLower K) x=a*x+b := by
  intro x hx
  have preserves (p:Cart) (hp:p∈K):oblique a b p∈K:=by
    have he : oblique a b p∈oblique a b '' (K:Set Cart) := ⟨p,hp,rfl⟩
    change oblique a b p∈(K:Set Cart)
    simpa only [H] using he
  have t:=lower_le (preserves _ (upper_mem hx))
  have l:=le_upper (preserves _ (lower_mem hx))
  change -negLower K x≤2*(a*x+b)-upper K x at t
  change 2*(a*x+b)-(-negLower K x)≤upper K x at l
  unfold midChord;linarith

def centerShear (a b:ℝ) (p:Cart) : Cart:=(p.1,p.2-(a*p.1+b))

lemma centered_is_shear (K:CartBody) (a b:ℝ) (hc:∀ x∈domain K,midChord (upper K) (negLower K) x=a*x+b) :
    (centered K:Set Cart)=centerShear a b '' (K:Set Cart) := by
  ext ⟨x,y⟩; change (x,y)∈centered K ↔ _; rw [centered_mem];constructor
  · rintro ⟨hx,hL,hU⟩
    have he:=hc x hx
    refine ⟨(x,y+(a*x+b)),(mem_between K _ _).mpr ⟨hx,?_,?_⟩,Prod.ext rfl (by dsimp [centerShear];ring)⟩
    · unfold halfWidth at hL;unfold midChord at he;linarith
    · unfold halfWidth at hU;unfold midChord at he;linarith
  · rintro ⟨⟨u,v⟩,hp,h⟩
    have ex:=show u=x from congrArg Prod.fst h
    have ey:=show v-(a*u+b)=y from congrArg Prod.snd h
    subst x;subst y
    have S:=(mem_between K u v).mp hp;have he:=hc u S.1
    refine ⟨S.1,?_,?_⟩ <;> unfold halfWidth <;> unfold midChord at he <;> linarith [S.2.1,S.2.2]

private abbrev E0:=LinearIsometryEquiv.refl ℝ Plan

lemma centerShear_frames (K:PlanBody) (a b:ℝ) :
    (chartBody E0 (affImage (triParam (coords E0) (-a) 1 (-b)) K):Set Cart)=centerShear a b '' (chartBody E0 K:Set Cart) := by
  change coords E0 '' (affApply _ '' (K:Set Plan))=centerShear a b '' (coords E0 '' (K:Set Plan))
  rw [Set.image_image,Set.image_image]; congr 1; funext p; rw [tri_apply]; unfold centerShear;ext <;> simp; ring

/-- An affine midpoint profile implies equality of the actual normalized iid events. -/
theorem affine_midpoint_iid_equal (k : ℕ) (K:CartBody) (hk:volume (K:Set Cart)≠0)
    (a b:ℝ) (h:∀x∈Ioo (leftEnd K) (rightEnd K),midChord (upper K) (negLower K) x=a*x+b) :
    polygonProb (k+4) (K:Set Cart)=polygonProb (k+4) (centered K:Set Cart) := by
  have hc:=midpoint_of_oblique K a b (oblique_preserves K (positive_volume_has_interior K hk) a b h)
  let L:=unchart E0 K
  let T:=triParam (coords E0) (-a) 1 (-b)
  have hl:chartBody E0 L=K :=chart_unchart _ _
  have ht:|T.1.det|=1:=by simp [T,tri_det]
  have HA : AFEquality.bodyVolume (affImage T L)=AFEquality.bodyVolume L:=congrArg ENNReal.toReal (affImage_volume ht L)
  have hm:polyMass (k+4) (affImage T L)=polyMass (k+4) L:=polyMass_affImage _ _ ht
  have hpos:0<AFEquality.bodyVolume L:=ENNReal.toReal_pos (by rw [←chart_volume E0 L,hl];exact hk) L.isCompact.measure_ne_top
  have he : chartBody E0 (affImage T L)=centered K := by
    apply SetLike.ext';rw [centered_is_shear K a b hc,centerShear_frames L a b,hl]
  rw [←he,←hl]
  apply le_antisymm
  · exact (prob_le_iff_mass _ E0 hpos HA).mpr hm.ge
  · exact (prob_le_iff_mass _ E0 (by rwa [HA]) HA.symm).mpr hm.le
  

#print axioms affine_midpoint_iid_equal
end
end KiwiLean.S0004.Chords
