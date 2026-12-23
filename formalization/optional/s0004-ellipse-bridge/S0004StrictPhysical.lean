import S0004SteinerFibre
import S0004StrictAverage
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Interval.Set.ProjIcc

/-! Strictness when the genuine midpoint deviation at a physical interior point
is nonzero. The endpoint sample space, finite nonzero measure, compact support,
positive/nonnegative clearances, limiting shifts, and all-subset comparison are
constructed here, not passed in as analytic or geometric hypotheses. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped Pointwise Topology BigOperators
noncomputable section

abbrev EndDomain (r : EndpointPlane) := ↥(Icc (-r) r)
def endMeasure (r : EndpointPlane) : Measure (EndDomain r) := Measure.comap Subtype.val volume

lemma endMeasure_univ (r : EndpointPlane) : endMeasure r univ = volume (Icc (-r) r) := by
  rw [endMeasure,comap_subtype_coe_apply measurableSet_Icc,Set.image_univ,Subtype.range_coe]

instance (r : EndpointPlane) : IsFiniteMeasure (endMeasure r) :=
  ⟨by rw [endMeasure_univ]; exact isCompact_Icc.measure_lt_top⟩

lemma endMeasure_pos (r : EndpointPlane) (hr : ∀ i, 0<r i) : (endMeasure r).real univ ≠ 0 := by
  rw [measureReal_def,endMeasure_univ,Real.volume_Icc_pi_toReal (a := -r) (b := r) (fun i => (neg_nonpos.mpr (hr i).le).trans (hr i).le)]
  exact (Finset.prod_pos fun i _ => sub_pos.mpr ((neg_lt_zero.mpr (hr i)).trans (hr i))).ne'

lemma openClosedEndpoint_ae (r:EndpointPlane) : endpointRect r =ᵐ[volume] Icc (-r) r := by
  have h : endpointRect r = pi univ (fun i => Ioo (-r i) (r i)) := by ext v; simp [endpointRect]
  rw [h]; exact Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ)) (f := -r) (g := r)

lemma positiveClamp (t:ℝ) : max (-1:ℝ) (min t 1) ∈ Icc (-1:ℝ) 1 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩

lemma clamp_mem {t:ℝ} (ht:t∈Icc (-1:ℝ) 1) : max (-1:ℝ) (min t 1)=t := by rw [min_eq_left ht.2,max_eq_right ht.1]

def bend (H J:ℝ→ℝ) (a s b:ℝ) :ℝ := midChord H J s-chordLine a b (midChord H J a) (midChord H J b) s

def physicalShift (H J:ℝ→ℝ) (a s b:ℝ) (p:EndpointPlane) :ℝ := halfWidth H J s-chordLine a b (p 0) (p 1) s

lemma physicalUpper_shift (H J:ℝ→ℝ) (a s b t:ℝ) (p:EndpointPlane) :
    physicalUpper H J a b t p s = physicalShift H J a s b p+bend H J a s b*t := by
  unfold physicalUpper physicalShift bend; ring

lemma physicalUpper_pair_sum (H J:ℝ→ℝ) (a q b t:ℝ) (p:EndpointPlane) :
    physicalUpper H J a b t p q + physicalUpper H J a b (-t) (-p) q = H q+J q := by
  simp [physicalUpper,halfWidth,chordLine,Pi.neg_apply]; ring

lemma physicalUpper_closed (H J:ℝ→ℝ) {a q b t:ℝ} (haq:a<q) (hqb:q<b)
    (hH:ConcaveOn ℝ (Icc a b) H) (hJ:ConcaveOn ℝ (Icc a b) J) (ht:t∈Icc (-1:ℝ) 1)
    (p:EndpointPlane) (hp:p∈Icc (-(endpointRadii a b H J)) (endpointRadii a b H J)) :
    0≤physicalUpper H J a b t p q := by
  let f := physicalUpper H J a b t p
  have hab := haq.trans hqb
  have ha : 0≤f a := by
    change 0≤physicalUpper H J a b t p a
    simp only [physicalUpper,(chordLine_endpoints hab _ _).1,sub_self,mul_zero,add_zero]
    exact sub_nonneg.mpr (hp.2 0)
  have hb : 0≤f b := by
    change 0≤physicalUpper H J a b t p b
    simp only [physicalUpper,(chordLine_endpoints hab _ _).2,sub_self,mul_zero,add_zero]
    exact sub_nonneg.mpr (hp.2 1)
  have hn := concave_secant_numerator (physicalUpper_concave hH hJ ht p) (show a∈Icc a b from ⟨le_rfl,hab.le⟩)
    (show b∈Icc a b from ⟨hab.le,le_rfl⟩) haq hqb
  exact nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg (sub_pos.mpr hqb).le ha) (mul_nonneg (sub_pos.mpr haq).le hb)).trans hn) (sub_pos.mpr hab)

lemma closed_neg_member (r:EndpointPlane) {p:EndpointPlane} (hp:p∈Icc (-r) r) : -p∈Icc (-r) r :=
  ⟨fun i => neg_le_neg (hp.2 i),fun i => by have h:=neg_le_neg (hp.1 i); simpa using h⟩

lemma physicalUpper_bounds (H J:ℝ→ℝ) {a q b t:ℝ} (haq:a<q) (hqb:q<b)
    (hH:ConcaveOn ℝ (Icc a b) H) (hJ:ConcaveOn ℝ (Icc a b) J) (ht:t∈Icc (-1:ℝ) 1)
    (p:EndpointPlane) (hp:p∈Icc (-(endpointRadii a b H J)) (endpointRadii a b H J)) :
    0≤physicalUpper H J a b t p q ∧ physicalUpper H J a b t p q ≤ H q+J q := by
  have h₀ := physicalUpper_closed H J haq hqb hH hJ ht p hp
  have h₁ := physicalUpper_closed H J haq hqb hH hJ (show -t∈Icc (-1:ℝ) 1 from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    (-p) (closed_neg_member _ hp)
  exact ⟨h₀,(le_add_of_nonneg_right h₁).trans_eq (physicalUpper_pair_sum H J a q b t p)⟩

lemma continuousAt_inner_edge {H:ℝ→ℝ} {a s b:ℝ} (hs:a<s) (hb:s<b) (hH:ConcaveOn ℝ (Icc a b) H) :
    ContinuousAt H s := by
  have h : s∈interior (Icc a b) := by rw [interior_Icc]; exact ⟨hs,hb⟩
  exact (hH.continuousOn_interior s h).continuousAt (isOpen_interior.mem_nhds h)

private lemma tendsto_shifted_site (s:ℝ) (j:ℕ) : Tendsto (fun e:ℝ => s+e*(j:ℝ)) (𝓝[>] 0) (𝓝 s) := by
  have h : Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x:=s)).add (h.mul_const (j:ℝ))

/-- The ceiling used in the DCT. Reflection of `(t,p)` constructs the lower
one. Clamping is irrelevant on [-1,1] and allows a globally typed parameter. -/
def physicalClusterCeiling (k:ℕ) (H J:ℝ→ℝ) {a s b:ℝ} (has:a<s) (hsb:s<b)
    (hH:ConcaveOn ℝ (Icc a b) H) (hJ:ConcaveOn ℝ (Icc a b) J) (t:ℝ)
    (f:EndDomain (endpointRadii a b H J)→EndpointPlane) (hf:Continuous f)
    (hfmem:∀p,f p∈Icc (-(endpointRadii a b H J)) (endpointRadii a b H J)) :
    ClusterCeiling (k+2) (EndDomain (endpointRadii a b H J)) (H s+J s+1) := by
  let t' := max (-1:ℝ) (min t 1)
  have hHc:=continuousAt_inner_edge has hsb hH
  have hJc:=continuousAt_inner_edge has hsb hJ
  refine ⟨fun e p i=> physicalUpper H J a b t' (f p) (s+e*(i.val:ℝ)),
    fun p=>physicalUpper H J a b t' (f p) s,?_,?_,?_,?_⟩
  · intro e i; unfold physicalUpper chordLine; fun_prop
  · have hbnd : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i:Fin (k+2), a<s+e*(i.val:ℝ) ∧ s+e*(i.val:ℝ)<b ∧
        H (s+e*(i.val:ℝ))+J (s+e*(i.val:ℝ)) ≤ H s+J s+1 := by
      apply Filter.eventually_all.mpr; intro i
      let h := tendsto_shifted_site s i.val
      have hw := ((hHc.add hJc).tendsto.comp h).eventually_lt_const (lt_add_one (H s+J s))
      exact ((h.eventually_const_lt has).and ((h.eventually_lt_const hsb).and hw)).mono fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.le⟩
    filter_upwards [hbnd] with e he
    intro p i
    have H' := physicalUpper_bounds H J (he i).1 (he i).2.1 hH hJ (positiveClamp t) (f p) (hfmem p)
    exact ⟨H'.1,H'.2.trans (he i).2.2⟩
  · exact fun p=>physicalUpper_closed H J has hsb hH hJ (positiveClamp t) (f p) (hfmem p)
  · intro p i
    have hc : ContinuousAt (physicalUpper H J a b t' (f p)) s := by
      unfold physicalUpper halfWidth midChord chordLine; fun_prop
    exact hc.tendsto.comp (tendsto_shifted_site s i.val)

lemma uniformCluster_ends (k:ℕ) (a s b e:ℝ) : uniformCluster k a s b e 0=a ∧ uniformCluster k a s b e (k+2+1)=b :=
  ⟨clusterSites_left ..,clusterSites_right ..⟩

lemma uniformCluster_node (k:ℕ) (a s b e:ℝ) (i:Fin (k+2)) :
    uniformCluster k a s b e (i.val+1)=s+e*(i.val:ℝ) :=
  clusterSites_mid _ _ _ _ _ _ (by have hi:=i.isLt; omega)

lemma eventually_uniformCluster_strict (k:ℕ) {a s b:ℝ} (has:a<s) (hsb:s<b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), StrictMono (uniformCluster k a s b e) := by
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),(tendsto_shifted_site s 0).eventually_const_lt has,
    (tendsto_shifted_site s (k+1)).eventually_lt_const hsb] with e he ha hb
  exact clusterSites_mono _ _ _ _ _ _ (fun _ _ h=>Nat.cast_lt.mpr h) he ha hb

/-- Nonnegative chain products are individually dominated by deterministic
projection volumes on the compact endpoint parameter space. -/
lemma raw_cluster_eq_integral {Ω :Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (k : ℕ) (a s b B e :ℝ) (U V : ClusterCeiling (k+2) Ω B) (w : Fin (k+2) → ℝ)
    (hU:∀p,U.sample e p≤w) (hV:∀p,V.sample e p≤w) :
    rawClusterAverage μ k a s b B U V e = ∫ p, assignmentMass (uniformCluster k a s b e) (U.sample e p) (V.sample e p) ∂μ := by
  unfold rawClusterAverage assignmentMass
  rw [integral_finsetSum]
  · rfl
  · intro S _
    let x := uniformCluster k a s b e
    let Z(s:Finset (Fin (k+2))) := volume.real (selectedChain x w s)
    have hbnd (T : Finset (Fin (k+2))) (A:ClusterCeiling (k+2) Ω B) (hA:∀p,A.sample e p≤w) (p:Ω) :
        volume.real (selectedChain x (A.sample e p) T) ≤ Z T :=
      measureReal_mono (polygonalPoly_mono _ (fun i=>hA p _)) (polygonalPoly_volume_ne_top _ _)
    apply (integrable_const (μ:=μ) (Z S*Z Sᶜ)).mono'
    · exact ((measurable_polygonalPoly_volume _ _ (fun i => U.meas e _)).mul
        (measurable_polygonalPoly_volume _ _ (fun i => V.meas e _))).aestronglyMeasurable
    · apply Filter.Eventually.of_forall; intro p
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      exact mul_le_mul (hbnd S U hU p) (hbnd Sᶜ V hV p) measureReal_nonneg measureReal_nonneg

/-- Physical strict comparison before integrating the abscissae: for *every*
sufficiently small ε>0 all `k+2` genuine distinct interior positions near `s`
strictly favor the Steiner-centred profile. -/
theorem strict_physical_cluster (k:ℕ) (H J:ℝ→ℝ) {a s b:ℝ} (has:a<s) (hsb:s<b)
    (hH:ConcaveOn ℝ (Icc a b) H) (hJ:ConcaveOn ℝ (Icc a b) J) (hA:0<halfWidth H J a) (hB:0<halfWidth H J b)
    (hS:0<H s+J s) (hδ:bend H J a s b≠0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), endpointAverage (k+2) (uniformCluster k a s b e) H J 1 <
      endpointAverage (k+2) (uniformCluster k a s b e) H J 0 := by
  let r:=endpointRadii a b H J
  let μ:=endMeasure r
  let W:=H s+J s
  let B:=W+1
  let U(t:ℝ) := physicalClusterCeiling k H J has hsb hH hJ t (fun p=>p.val) continuous_subtype_val (fun p=>p.property)
  let V(t:ℝ) := physicalClusterCeiling k H J has hsb hH hJ (-t) (fun p=>-p.val) continuous_subtype_val.neg (fun p=>closed_neg_member r p.property)
  let x (e:ℝ) := uniformCluster k a s b e
  let g(e t:ℝ) := rawClusterAverage μ k a s b B (U t) (V t) e
  have hμ : μ.real univ≠0 := endMeasure_pos r (fun i => by fin_cases i <;> first | exact hA | exact hB)
  have ident (e:ℝ) (hx:StrictMono (x e)) (t:ℝ) (ht:t∈Icc (-1:ℝ) 1) : g e t=endpointAverage (k+2) (x e) H J t := by
    have hnt : -t∈Icc (-1:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have h0 := (uniformCluster_ends k a s b e).1
    have h1 := (uniformCluster_ends k a s b e).2
    have eu (p:EndDomain r) : (U t).sample e p = upperKnots (x e) H J t p.val := by ext i; simp [U,physicalClusterCeiling,upperKnots,x,h0,h1,uniformCluster_node,clamp_mem ht]
    have ev (p:EndDomain r) : (V t).sample e p = lowerKnots (x e) H J t p.val := by ext i; simp [V,physicalClusterCeiling,lowerKnots,upperKnots,x,h0,h1,uniformCluster_node,clamp_mem hnt]
    let w (i:Fin (k+2)) := H (x e (i.val+1))+J (x e (i.val+1))
    have bounds (p:EndDomain r) (i:Fin (k+2)) :
        (U t).sample e p i ≤ w i ∧ (V t).sample e p i ≤ w i := by
      let q:=x e (i.val+1)
      have hl:a<q := h0 ▸ hx (Nat.zero_lt_succ i.val)
      have hr:q<b := h1 ▸ hx (show i.val+1 < k+2+1 by have H':=i.isLt; omega)
      have hu:=physicalUpper_bounds H J hl hr hH hJ ht p.val p.property
      have hv:=physicalUpper_bounds H J hl hr hH hJ hnt (-p.val) (closed_neg_member _ p.property)
      rw [eu,ev]; simpa [lowerKnots,upperKnots,x,h0,h1,q,w] using And.intro hu.2 hv.2
    rw [show g e t = ∫ p, assignmentMass (x e) ((U t).sample e p) ((V t).sample e p) ∂μ from
      raw_cluster_eq_integral μ k a s b B e (U t) (V t) w (fun p i=>(bounds p i).1) (fun p i=>(bounds p i).2)]
    simp_rw [eu,ev]
    let f0 (p : EndpointPlane) := assignmentMass (x e) (upperKnots (m := k+2) (x e) H J t p) (lowerKnots (x e) H J t p)
    change (∫ p : EndDomain r, f0 p.val ∂(Measure.comap Subtype.val volume)) = _
    rw [integral_subtype_comap (s := Icc (-r) r) measurableSet_Icc f0,endpointAverage,rectangleAssignment,integral_indicator (endpointRect_measurable _)]
    unfold f0
    simpa [x,h0,h1,r] using (setIntegral_congr_set (f:=fun p=>assignmentMass (x e) (upperKnots (m:=k+2) (x e) H J t p) (lowerKnots (x e) H J t p)) (openClosedEndpoint_ae r)).symm
  have hm := eventually_uniformCluster_strict k has hsb
  let I:=Icc (-1:ℝ) 1
  have qg : ∀ᶠ e in 𝓝[>] (0:ℝ), QuasiconcaveOn ℝ I (g e) := by
    filter_upwards [hm] with e he
    have ends:=uniformCluster_ends k a s b e
    have HC : ConcaveOn ℝ (Icc (x e 0) (x e (k+2+1))) H := by simpa [x,ends.1,ends.2] using hH
    have JC : ConcaveOn ℝ (Icc (x e 0) (x e (k+2+1))) J := by simpa [x,ends.1,ends.2] using hJ
    have HQ:=endpointAverage_quasiconcave (x e) he H J (by omega:0<k+2) HC JC
    intro c
    have eq : {t∈I | c≤g e t} = {t∈I | c≤endpointAverage (k+2) (x e) H J t} := by
      ext t; by_cases h:t∈I
      · simp [h,ident e he t h]
      · simp [h]
    rw [eq]; exact HQ c
  have eg : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀t∈I,g e (-t)=g e t := by
    filter_upwards [hm] with e he t ht
    have hnt:-t∈I:=⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [ident e he _ ht,ident e he _ hnt,endpointAverage_even]
  let ρ (p:EndDomain r) := physicalShift H J a s b p.val
  have hρ : Continuous ρ := by
    have ce (i : Fin 2) : Continuous (fun p : EndDomain r => p.val i) := (continuous_apply i).comp continuous_subtype_val
    unfold ρ physicalShift chordLine
    exact continuous_const.sub (((continuous_const.mul (ce 0)).add (continuous_const.mul (ce 1))).div_const _)
  have ul (t:ℝ) (ht:t∈I) (p:EndDomain r) : (U t).limit p = ρ p+bend H J a s b*t := by simp [U,physicalClusterCeiling,clamp_mem ht,ρ,physicalUpper_shift]
  have vl (t:ℝ) (ht:t∈I) (p:EndDomain r) : (V t).limit p = W-(ρ p+bend H J a s b*t) := by
    have ht':-t∈I:=⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hh:=physicalUpper_pair_sum H J a s b t p.val
    simp only [physicalUpper_shift] at hh
    simp only [V,physicalClusterCeiling,clamp_mem ht',physicalUpper_shift,ρ,W]
    linarith
  have H' := strict_raw_cluster_average (k := k) (B := B) (W := W) μ has hsb (show 0 ≤ B by dsimp [B,W]; linarith) hS hδ hμ ρ hρ U V ul vl qg eg
  filter_upwards [hm,H'] with e he hlt
  change g e 1<g e 0 at hlt
  rw [ident e he 1 (by constructor <;> norm_num),ident e he 0 (by constructor <;> norm_num)] at hlt
  exact hlt

#print axioms strict_physical_cluster
end
end KiwiLean.S0004
