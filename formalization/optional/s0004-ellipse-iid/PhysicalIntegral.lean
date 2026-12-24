import MovingAxis
import S0004PhysicalCeilings
import Mathlib.MeasureTheory.Group.Prod

/-! Composition with the actual endpoint-average interface of the ellipse
lane. The joint change of variables is an explicitly proved measure-
preserving skew translation followed by permutation of the height coordinates.
No conditional density or hull identification is an assumption. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
noncomputable section

/-- Barycentric physical chords over D, at parameter t. -/
def slab (D : Set ℝ) (H J : ℝ→ℝ) (t : ℝ) : Set Plane :=
  {z | z.1∈D ∧ t*midChord H J z.1-halfWidth H J z.1≤z.2 ∧ z.2≤t*midChord H J z.1+halfWidth H J z.1}

lemma slab_measurable {D : Set ℝ} (hD : MeasurableSet D) {H J : ℝ→ℝ}
    (hH : Measurable H) (hJ : Measurable J) (t : ℝ) : MeasurableSet (slab D H J t) := by
  have mw : Measurable (halfWidth H J) := (hH.add hJ).div_const 2
  have mc : Measurable (midChord H J) := (hH.sub hJ).div_const 2
  exact (measurable_fst hD).inter ((measurableSet_le (((mc.comp measurable_fst).const_mul t).sub
    (mw.comp measurable_fst)) measurable_snd).inter (measurableSet_le measurable_snd
      (((mc.comp measurable_fst).const_mul t).add (mw.comp measurable_fst))))

lemma slab_area_eq (D : Set ℝ) (hD : MeasurableSet D) (H J : ℝ→ℝ)
    (hH : Measurable H) (hJ : Measurable J) (t : ℝ) :
    volume (slab D H J t)=volume (slab D H J 0) := by
  change (volume.prod volume) _=(volume.prod volume) _
  rw [Measure.prod_apply (slab_measurable hD hH hJ t),Measure.prod_apply (slab_measurable hD hH hJ 0)]
  apply lintegral_congr; intro x
  by_cases hx : x∈D
  · have eq (s : ℝ) : Prod.mk x ⁻¹' slab D H J s =
        Icc (s*midChord H J x-halfWidth H J x) (s*midChord H J x+halfWidth H J x) := by
      ext z; simp [slab,hx]
    rw [eq,eq,Real.volume_Icc,Real.volume_Icc]; congr 1; ring
  · have eq (s:ℝ) : Prod.mk x ⁻¹' slab D H J s=∅ := by ext z; simp [slab,hx]
    rw [eq,eq]

variable {m : ℕ}

private def centers (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) : EndpointPlane :=
  Fin.cons (t*midChord H J (x 0)) (fun _ => t*midChord H J (x (m+1)))

private def baseline (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (q : ℝ) : ℝ :=
  chordLine (x 0) (x (m+1)) (t*midChord H J (x 0)+p 0) (t*midChord H J (x (m+1))+p 1) q

private def draw (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (w : EndpointPlane×(Fin m→ℝ)) (i : Fin (m+2)) : ℝ :=
  pad w.2 i+baseline (m:=m) x H J t w.1 (absc m x i)

private theorem draw_preserving (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (t : ℝ) :
    MeasurePreserving (draw (m:=m) x H J t) volume volume := by
  let c := centers (m:=m) x H J t
  let shift (p : EndpointPlane×(Fin m→ℝ)) := (c+p.1,p.2)
  have mp : MeasurePreserving shift volume volume :=
    (measurePreserving_add_left (volume : Measure EndpointPlane) c).prod
      (MeasurePreserving.id (volume : Measure (Fin m→ℝ)))
  have eq : draw (m:=m) x H J t = sampleHeights x ∘ shift := by
    funext w i
    simp only [draw,Function.comp_apply,sampleHeights,baseline,movingLine,chordLine,shift,
      Pi.add_apply,c,centers,Fin.cons_zero,Fin.cons_one]
  rw [eq]; exact (sampleHeights_preserving x hx).comp mp

private lemma band_equiv (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (z : Fin m→ℝ) (i : Fin m) :
    let q := x (i.val+1)
    (t*midChord H J q-halfWidth H J q≤draw x H J t (p,z) (midSite i) ∧
     draw x H J t (p,z) (midSite i)≤t*midChord H J q+halfWidth H J q) ↔
     -lowerKnots x H J t p i≤z i ∧ z i≤upperKnots x H J t p i := by
  let q := x (i.val+1)
  have up : upperKnots (m:=m) x H J t p i =
      t*midChord H J q+halfWidth H J q-baseline (m:=m) x H J t p q := by
    unfold q upperKnots physicalUpper baseline chordLine; ring
  have lo : lowerKnots (m:=m) x H J t p i =
      baseline (m:=m) x H J t p q-(t*midChord H J q-halfWidth H J q) := by
    unfold q lowerKnots upperKnots physicalUpper baseline chordLine
    simp only [Pi.neg_apply]; ring
  rw [lo,up]
  simp only [draw,pad_mid]
  change (_≤z i+baseline (m:=m) x H J t p q ∧ z i+baseline (m:=m) x H J t p q≤_)↔_
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private lemma draw_turn (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (z : Fin m→ℝ)
    (i j k : Fin (m+2)) :
    turn (absc m x) (draw x H J t (p,z)) i j k = turn (absc m x) (pad z) i j k := by
  unfold turn draw baseline chordLine; ring

private lemma draw_independent (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (t : ℝ)
    (p : EndpointPlane) (z : Fin m→ℝ) (hg : NoThree (absc m x) (pad z)) :
    ConvexIndependent ℝ (fun i => (absc m x i,draw x H J t (p,z) i)) ↔
    ConvexIndependent ℝ (fun i => (absc m x i,pad z i)) := by
  have hr : NoThree (absc m x) (draw x H J t (p,z)) := by
    intro i j k hi hk; rw [draw_turn]; exact hg i j k hi hk
  rw [convexIndependent_iff_sides _ _ (absc_strict hx) hr,convexIndependent_iff_sides _ _ (absc_strict hx) hg]
  simp only [UpperAt,turn_neg,draw_turn]

private lemma endpoint_box (x : ℕ→ℝ) (hx : StrictMono x) (D : Set ℝ) (hD : ∀ i, absc m x i∈D)
    (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (z : Fin m→ℝ) :
    let r := endpointRadii (x 0) (x (m+1)) H J
    (∀ i, (absc m x i,draw x H J t (p,z) i)∈slab D H J t) ↔
      (∀ e : Fin 2, -r e≤p e ∧ p e≤r e) ∧ heightBox (upperKnots x H J t p) (lowerKnots x H J t p) z := by
  let r := endpointRadii (x 0) (x (m+1)) H J
  have hab : x 0<x (m+1) := hx (by omega)
  have band (c u v : ℝ) : (c-u≤c+v ∧ c+v≤c+u) ↔ -u≤v ∧ v≤u := by
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  have d0 : draw x H J t (p,z) 0=t*midChord H J (x 0)+p 0 := by
    change pad z 0+chordLine (x 0) (x (m+1)) _ _ (x 0)=_
    rw [pad_first,zero_add,(chordLine_endpoints hab _ _).1]
  have d1 : draw x H J t (p,z) (Fin.last (m+1))=t*midChord H J (x (m+1))+p 1 := by
    change pad z (Fin.last (m+1))+chordLine (x 0) (x (m+1)) _ _ (x (m+1))=_
    rw [pad_last,zero_add,(chordLine_endpoints hab _ _).2]
  have A : (absc m x 0,draw x H J t (p,z) 0)∈slab D H J t ↔ -r 0≤p 0 ∧ p 0≤r 0 := by
    apply Iff.trans (and_iff_right (hD 0)); rw [d0]; exact band _ _ _
  have B : (absc m x (Fin.last (m+1)),draw x H J t (p,z) (Fin.last (m+1)))∈slab D H J t ↔
      -r 1≤p 1 ∧ p 1≤r 1 := by
    apply Iff.trans (and_iff_right (hD _)); rw [d1]; exact band _ _ _
  have C (i : Fin m) : (absc m x (midSite i),draw x H J t (p,z) (midSite i))∈slab D H J t ↔
      -lowerKnots x H J t p i≤z i ∧ z i≤upperKnots x H J t p i := by
    apply Iff.trans (and_iff_right (hD _)); exact band_equiv x H J t p z i
  constructor
  · intro a; refine ⟨fun i=>?_,fun i=>(C i).mp (a _)⟩
    fin_cases i
    · exact A.mp (a _)
    · exact B.mp (a _)
  · rintro ⟨e,inside⟩ i
    rcases site_cases i with rfl | rfl | ⟨u,rfl⟩
    · exact A.mpr (e 0)
    · exact B.mpr (e 1)
    · exact (C u).mpr (inside u)

private lemma no_edge (r : EndpointPlane) :
    ∀ᵐ p : EndpointPlane ∂volume, (∀ i, -r i≤p i ∧ p i≤r i) ↔ p∈endpointRect r := by
  have A : ∀ᵐ p : EndpointPlane ∂volume, ∀i, p i≠ -r i ∧ p i≠r i :=
    ae_all_iff.mpr fun i=>(Measure.ae_eval_ne (fun _ : Fin 2=>(volume : Measure ℝ)) i (-r i)).and
      (Measure.ae_eval_ne (fun _ : Fin 2=>(volume : Measure ℝ)) i (r i))
  filter_upwards [A] with p hp
  constructor
  · intro h i; exact ⟨lt_of_le_of_ne (h i).1 (hp i).1.symm,lt_of_le_of_ne (h i).2 (hp i).2⟩
  · intro h i; exact ⟨(h i).1.le,(h i).2.le⟩

/-- Literal fixed-abscissa vertical mass = the same real endpoint average
used by the AF/Steiner lane. Both extreme variables and their boundary
null sets are handled explicitly. -/
theorem labelledFibre_eq_endpointAverage (x : ℕ→ℝ) (hx : StrictMono x) (D : Set ℝ)
    (hxD : ∀ i, absc m x i∈D) (H J : ℝ→ℝ) {t : ℝ}
    (hK : MeasurableSet (slab D H J t))
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H)
    (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J) (ht : t∈Icc (-1:ℝ) 1) :
    volume (labelledFibre (slab D H J t) (absc m x)) = ENNReal.ofReal (endpointAverage m x H J t) := by
  let K := slab D H J t
  let E := labelledFibre K (absc m x)
  let T := draw (m:=m) x H J t
  let r := endpointRadii (x 0) (x (m+1)) H J
  have hE : MeasurableSet E := measurable_prodMk_left (x:=absc m x) (measurable_fibre_pair hK)
  have mp : MeasurePreserving T volume volume := draw_preserving x hx H J t
  change volume E=_
  rw [← mp.measure_preimage hE.nullMeasurableSet]
  change (volume.prod volume) (T ⁻¹' E)=_
  rw [Measure.prod_apply (mp.measurable hE)]
  change _=ENNReal.ofReal (∫ p,rectangleAssignment m x H J t p)
  rw [ofReal_integral_eq_lintegral_ofReal (rectAssignment_integrable x hx H J hH hJ ht)
    (ae_of_all _ (fun p => rectangleAssignment_nonneg m x H J t p))]
  apply lintegral_congr_ae
  filter_upwards [no_edge r] with p hp
  let U := upperKnots (m:=m) x H J t p
  let V := lowerKnots (m:=m) x H J t p
  by_cases h : p∈endpointRect r
  · obtain ⟨hu,hv,_,_⟩ := physical_pair_data x hx H J hH hJ ht h
    have eq : Prod.mk p ⁻¹' T ⁻¹' E =ᵐ[volume] flattenedEvent x U V := by
      filter_upwards [ae_noThree_fixed_ends (absc m x) (absc_strict hx)] with z hz
      apply propext
      change ((∀i, (absc m x i,draw x H J t (p,z) i)∈K) ∧ _) ↔ _
      have hb : (∀ i, (absc m x i,draw x H J t (p,z) i)∈K) ↔
          (∀ i, -r i≤p i ∧ p i≤r i) ∧ heightBox U V z := endpoint_box x hx D hxD H J t p z
      exact and_congr (hb.trans (and_iff_right (hp.mpr h))) (draw_independent x hx H J t p z hz)
    have fin : volume (flattenedEvent x U V)≠⊤ := by
      exact ((measure_mono (show flattenedEvent x U V ⊆ Icc (-V) U from
        fun z hz=>⟨fun i=>(hz.1 i).1,fun i=>(hz.1 i).2⟩)).trans_lt isCompact_Icc.measure_lt_top).ne
    rw [measure_congr eq,rectangleAssignment,indicator_of_mem h]
    change volume (flattenedEvent x U V)=ENNReal.ofReal (∑ s : Finset (Fin m),
      volume.real (selectedChain x U s)*volume.real (selectedChain x V sᶜ))
    rw [←flattened_volume_real x hx U V (fun i=>(hu i).le) (fun i=>(hv i).le),measureReal_def,ENNReal.ofReal_toReal fin]
  · have empty : Prod.mk p ⁻¹' T ⁻¹' E=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact h (hp.mp ((endpoint_box x hx D hxD H J t p z).mp hz.1).1)
    rw [empty,measure_empty,rectangleAssignment,indicator_of_notMem h,ENNReal.ofReal_zero]


#print axioms slab_area_eq
#print axioms labelledFibre_eq_endpointAverage

end
end KiwiLean.S0004.IID
