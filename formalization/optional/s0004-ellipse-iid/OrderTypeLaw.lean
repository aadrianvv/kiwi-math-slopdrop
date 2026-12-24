import OrientedHull
import S0004ProbContinuity
import KiwiLean.S0004.GreenDeterminant
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The continuity result in the ellipse lane applies to the actual law:
the abstract Boolean cube mass, with the explicit vertex predicate, times
the physical product of widths is exactly the ordinate-fibre volume. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function Matrix Filter
open scoped ENNReal BigOperators Topology
noncomputable section

/-- Boolean predicate fed to the finite-order-type continuity lemma:
the orientation is positive on every bracketing triple at this middle
label, or on none of them. -/
def convexOrderType (n : ℕ) (s : OrderedTriple n→Bool) : Bool := by
  classical
  exact decide (∀ j : Fin n,
    (∀ T : OrderedTriple n, T.val.2.1=j → s T=true) ∨
    (∀ T : OrderedTriple n, T.val.2.1=j → s T=false))

theorem convexOrderType_iff {n : ℕ} (x y : Fin n→ℝ) (hx : StrictMono x) (hg : NoThree x y) :
    convexOrderType n (fun T => decide (0<middleOrientation x y T))=true ↔
      ConvexIndependent ℝ (fun i=>(x i,y i)) := by
  classical
  rw [convexIndependent_iff_sides x y hx hg]
  simp only [convexOrderType,decide_eq_true_eq,decide_eq_false_iff_not]
  apply forall_congr'; intro j
  apply or_congr
  · constructor
    · intro h i k hi hk; exact h ⟨⟨i,j,k⟩,hi,hk⟩ rfl
    · rintro h ⟨⟨i,j',k⟩,hi,hk⟩ rfl; exact h i k hi hk
  · constructor
    · intro h i k hi hk
      have q := h ⟨⟨i,j,k⟩,hi,hk⟩ rfl
      rw [turn_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt q) (hg i j k hi hk))
    · rintro h ⟨⟨i,j',k⟩,hi,hk⟩ rfl
      have q:=h i k hi hk; rw [turn_neg] at q; exact not_lt.mpr (le_of_lt (neg_pos.mp q))


variable {n : ℕ}

private def cubeEvent (x : Fin n→ℝ) (lo w : ℝ→ℝ) : Set (Fin n→ℝ) :=
  Icc 0 1 ∩ {u | ConvexIndependent ℝ (fun i=>(x i,rankHeights x lo w u i))}

private lemma cube_event_real (x : Fin n→ℝ) (lo w : ℝ→ℝ) (hx : StrictMono x) (hw : ∀ i,0<w (x i)) :
    volume.real (cubeEvent x lo w)=orderTypeMass (convexOrderType n) lo w x := by
  let B := Icc (0 : Fin n→ℝ) 1
  let A := {u : Fin n→ℝ | ConvexIndependent ℝ (fun i => (x i,rankHeights x lo w u i))}
  have hA : MeasurableSet A := (isOpen_convexIndependent.measurableSet.preimage
    (by change Measurable (fun u : Fin n→ℝ => fun i=>(x i,lo (x i)+u i*w (x i))); fun_prop))
  have gp : ∀ᵐ u : Fin n→ℝ ∂volume, NoThree x (rankHeights x lo w u) := by
    have H : ∀ᵐ u : Fin n→ℝ ∂volume, ∀ T : OrderedTriple n,
        middleOrientation x (rankHeights x lo w u) T≠0 := by
      apply ae_all_iff.mpr; intro T; apply ae_iff.mpr
      simpa only [not_not] using rankOrientation_null x hx lo w hw T
    filter_upwards [H] with u hu
    intro i j k hi hk
    exact hu ⟨⟨i,j,k⟩,hi,hk⟩
  have ae : (fun u : Fin n→ℝ => if convexOrderType n (orderSigns x lo w u) then (1:ℝ) else 0)
      =ᵐ[volume.restrict B] A.indicator (fun _=>1) := by
    filter_upwards [ae_restrict_of_ae gp] with u hu
    have e : orderSigns x lo w u = fun T=>decide (0<middleOrientation x (rankHeights x lo w u) T) := by
      funext T; by_cases h:0<middleOrientation x (rankHeights x lo w u) T <;> simp [orderSigns,h]
    have eq := convexOrderType_iff x _ hx hu
    rw [e]; by_cases h : u∈A
    · simp [eq.mpr h,indicator_of_mem h]
    · have hnot : convexOrderType n _ ≠ true := fun hh => h (eq.mp hh)
      simp [hnot,indicator_of_notMem h]
  change volume.real (B∩A)=∫ u, _ ∂volume.restrict B
  rw [integral_congr_ae ae,integral_indicator_const 1 hA,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def,Measure.restrict_apply hA,Set.inter_comm]

/-- Normalized conditional fixed-cube probability to physical unpacked
ordinate volume; in particular, the strict clustered endpoint comparison is
not lost when passing to the open-neighborhood integral argument. -/
theorem labelledFibre_eq_widths_cube (K : Set Plane) (x : Fin n→ℝ) (hx : StrictMono x)
    (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hgraph : ∀i y, (x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    volume.real (labelledFibre K x) = (∏ i,w (x i))*orderTypeMass (convexOrderType n) lo w x := by
  classical
  let G := Matrix.diagonal (fun i : Fin n => w (x i))
  let a := fun i=>lo (x i)
  let C := cubeEvent x lo w
  have gc (z : Fin n→ℝ) (i : Fin n) : G.toLin' z i = w (x i)*z i := by
    simp [G,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  have affine (z : Fin n→ℝ) : a+G.toLin' z=rankHeights x lo w z := by
    funext i
    change lo (x i)+G.toLin' z i=lo (x i)+z i*w (x i)
    rw [gc,mul_comm (w (x i))]
  have e : labelledFibre K x = (fun v => a+v) '' (G.toLin' '' C) := by
    ext y
    constructor
    · rintro ⟨b,c⟩
      let z := fun i=>(y i-a i)/w (x i)
      have recon : a+G.toLin' z=y := by
        funext i; simp only [Pi.add_apply,gc,z]; field_simp [(hw i).ne']; ring
      have yh : rankHeights x lo w z=y := (affine z).symm.trans recon
      refine ⟨G.toLin' z,⟨z,⟨⟨?_,?_⟩,by simpa [yh] using c⟩,rfl⟩,recon⟩
      · intro i; exact div_nonneg (sub_nonneg.mpr ((hgraph i _).mp (b i)).1) (hw i).le
      · intro i; apply (div_le_iff₀ (hw i)).mpr
        have h:=((hgraph i _).mp (b i)).2; change y i-lo (x i)≤1*w (x i); linarith
    · rintro ⟨_,⟨z,⟨hz,c⟩,rfl⟩,rfl⟩
      change a+G.toLin' z∈labelledFibre K x
      rw [affine z]; refine ⟨fun i=>(hgraph i _).mpr ?_,c⟩
      change lo (x i) ≤ lo (x i)+z i*w (x i) ∧ lo (x i)+z i*w (x i)≤lo (x i)+w (x i)
      exact ⟨le_add_of_nonneg_right (mul_nonneg (hz.1 i) (hw i).le),
        add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right (hz.2 i) (hw i).le)⟩
  have tr : (fun v=>a+v) '' (G.toLin' '' C)=(fun v=> -a+v) ⁻¹' (G.toLin' '' C) := by
    ext v; constructor
    · rintro ⟨u,hu,rfl⟩; simpa using hu
    · intro hv; exact ⟨-a+v,hv,by simp⟩
  rw [e,tr,measureReal_def,measure_preimage_add]
  change volume.real (G.toLin' '' C)=_
  have detEq : G.det=∏i,w (x i) := Matrix.det_diagonal
  have massEq : volume.real C=orderTypeMass (convexOrderType n) lo w x := cube_event_real x lo w hx hw
  rw [real_volume_matrix_image,detEq,abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hw i).le)),massEq]

lemma locally_sorted {n : ℕ} (x : Fin n→ℝ) (hx : StrictMono x) :
    ∀ᶠ z in 𝓝 x, StrictMono z := by
  have h (i j : Fin n) : ∀ᶠ z : Fin n→ℝ in 𝓝 x, i<j → z i<z j := by
    by_cases h : i<j
    · exact (((continuous_apply i).continuousAt.tendsto.eventually_lt
        (continuous_apply j).continuousAt.tendsto (hx h))).mono fun _ hz _ => hz
    · exact .of_forall fun _ h' => (h h').elim
  exact (eventually_all.mpr fun i => eventually_all.mpr (h i)).mono fun _ hz _ _ hij => hz _ _ hij

/-- The probability-normalized ordinate fibre at fixed ordered abscissae
is the unit-cube order-type probability, with no endpoint/AF hypotheses. -/
theorem normalized_labelledFibre_eq_cube (K : Set Plane) (x : Fin n→ℝ) (hx : StrictMono x)
    (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hgraph : ∀i y,(x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    volume.real (labelledFibre K x)/(∏ i,w (x i)) = orderTypeMass (convexOrderType n) lo w x := by
  rw [labelledFibre_eq_widths_cube K x hx lo w hw hgraph]
  field_simp [(Finset.prod_pos fun i _=>hw i).ne']

/-- Continuity of the **true** probability-normalized ordinate fibre inside
the chord projection, with variable positive widths and distinct abscissae. -/
theorem continuousAt_normalized_labelledFibre (K : Set Plane) (D : Set ℝ) (x : Fin n→ℝ)
    (hx : StrictMono x) (hi : ∀i,x i∈interior D) (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hl : ∀i,ContinuousAt lo (x i)) (hwc : ∀i,ContinuousAt w (x i))
    (hgraph : ∀q∈D,∀y,(q,y)∈K ↔ y∈Icc (lo q) (lo q+w q)) :
    ContinuousAt (fun u:Fin n→ℝ=>volume.real (labelledFibre K u)/(∏i,w (u i))) x := by
  have hd : ∀ᶠ u in 𝓝 x, ∀i,u i∈interior D := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.tendsto (isOpen_interior.mem_nhds (hi i))
  have W : ∀ᶠ u in 𝓝 x, ∀i,0<w (u i) := eventually_all.mpr fun i =>
    ((hwc i).comp (f:=fun z : Fin n→ℝ=>z i) (continuous_apply i).continuousAt).tendsto.eventually_const_lt (hw i)
  have e : (fun u : Fin n→ℝ=>volume.real (labelledFibre K u)/(∏i,w (u i))) =ᶠ[𝓝 x]
      orderTypeMass (convexOrderType n) lo w := by
    filter_upwards [hd,W,locally_sorted x hx] with u hu wu su
    exact normalized_labelledFibre_eq_cube K u su lo w wu (fun i=>hgraph _ (interior_subset (hu i)))
  exact (continuousAt_orderTypeMass _ _ _ _ hx hw hl hwc).congr_of_eventuallyEq e

lemma actual_strict_of_ordered_gap {n : ℕ} {K L : Set Plane}
    (hK : MeasurableSet K) (hL : MeasurableSet L) (area : volume K=volume L)
    (h0 : volume L≠0) (hfin : volume L≠⊤)
    (hle : ∀ x : Fin n→ℝ, StrictMono x → volume (labelledFibre K x)≤volume (labelledFibre L x))
    (hgap : volume {x : Fin n→ℝ | x∈ordered n ∧ volume (labelledFibre K x)<volume (labelledFibre L x)}≠0) :
    polygonProb n K<polygonProb n L := by
  let ν : Measure (Fin n→ℝ) := volume.restrict (ordered n)
  let C := (volume L)⁻¹^n*(n.factorial:ℝ≥0∞)
  have cpos : C≠0 := by simp [C,hfin,Nat.factorial_ne_zero]
  have cfin : C≠⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr h0)) (by simp)
  have eqK : polygonProb n K=C*∫⁻x, volume (labelledFibre K x) ∂ν := by
    rw [polygonProb_ordered _ hK (area.trans_ne h0) (area.trans_ne hfin),area]
  have eqL : polygonProb n L=C*∫⁻x, volume (labelledFibre L x) ∂ν :=
    polygonProb_ordered _ hL h0 hfin
  let : IsProbabilityMeasure (ProbabilityTheory.cond volume K) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (area.trans_ne h0) (area.trans_ne hfin)
  have fin : polygonProb n K≠⊤ := by unfold polygonProb iidLaw; exact measure_ne_top _ _
  have fint : (∫⁻x, volume (labelledFibre K x) ∂ν)≠⊤ := by
    intro H; apply fin; rw [eqK,H,ENNReal.mul_top cpos]
  let S := {x : Fin n→ℝ | x∈ordered n ∧ volume (labelledFibre K x)<volume (labelledFibre L x)}
  have pos : ν S≠0 := by
    change volume.restrict (ordered n) S≠0
    rw [Measure.restrict_apply' (measurable_ordered _),inter_eq_left.mpr (fun x hx=>hx.1)]
    exact hgap
  rw [eqK,eqL]
  apply ENNReal.mul_lt_mul_right cpos cfin
  exact lintegral_strict_mono_of_ae_le_of_ae_lt_on (measurable_labelledFibre hL).aemeasurable fint
    ((ae_restrict_iff' (measurable_ordered n)).mpr (.of_forall fun x hx=>hle x hx)) pos
    (.of_forall fun _ hx=>hx.2)

private lemma finite_graph_fibre (K : Set Plane) (x : Fin n→ℝ) (lo w : ℝ→ℝ)
    (hgraph : ∀i y,(x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    volume (labelledFibre K x)≠⊤ := by
  have inc : labelledFibre K x ⊆ Icc (fun i=>lo (x i)) (fun i=>lo (x i)+w (x i)) :=
    fun _ hy => ⟨fun i=>((hgraph i _).mp (hy.1 i)).1,fun i=>((hgraph i _).mp (hy.1 i)).2⟩
  exact ((measure_mono inc).trans_lt isCompact_Icc.measure_lt_top).ne

/-- Genuine raw conditional mass is continuous as well. This follows by
multiplying the normalized probability by the (continuous) positive widths. -/
theorem continuousAt_actual_fibre (K : Set Plane) (D : Set ℝ) (x : Fin n→ℝ)
    (hx : StrictMono x) (hi : ∀i,x i∈interior D) (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hl : ∀i,ContinuousAt lo (x i)) (hwc : ∀i,ContinuousAt w (x i))
    (hgraph : ∀q∈D,∀y,(q,y)∈K ↔ y∈Icc (lo q) (lo q+w q)) :
    ContinuousAt (fun u:Fin n→ℝ=>volume.real (labelledFibre K u)) x := by
  have c (i : Fin n) : ContinuousAt (fun u:Fin n→ℝ=>w (u i)) x :=
    (hwc i).comp (f:=fun z : Fin n→ℝ=>z i) (continuous_apply i).continuousAt
  have wc : ContinuousAt (fun u:Fin n→ℝ=>∏i,w (u i)) x :=
    tendsto_finsetProd Finset.univ (fun i _=>(c i).tendsto)
  have t := (continuousAt_normalized_labelledFibre K D x hx hi lo w hw hl hwc hgraph).mul wc
  apply t.congr_of_eventuallyEq
  have N := wc.tendsto.eventually_const_lt (Finset.prod_pos fun i _=>hw i)
  filter_upwards [N] with u hu
  exact (div_mul_cancel₀ _ hu.ne').symm

/-- A strict gain at ONE interior tuple, together with pointwise weak fibre
domination on all sorted tuples, is enough for strict improvement of the
original normalized iid law of planar convex position. Positivity of the
witness open set is proved here, not passed in. No AF or assumed global
probability comparison in this endpoint. -/
theorem polygonProb_lt_of_one_fibre {K L : Set Plane} (hK : MeasurableSet K)
    (hL : MeasurableSet L) (area : volume K=volume L) (h0 : volume L≠0) (hfin : volume L≠⊤)
    (D : Set ℝ) (x : Fin n→ℝ) (hx : StrictMono x) (hi : ∀i,x i∈interior D)
    (r₁ w₁ r₂ w₂ : ℝ→ℝ) (hw₁ : ∀i,0<w₁ (x i)) (hw₂ : ∀i,0<w₂ (x i))
    (hr₁ : ∀i,ContinuousAt r₁ (x i)) (hc₁ : ∀i,ContinuousAt w₁ (x i))
    (hr₂ : ∀i,ContinuousAt r₂ (x i)) (hc₂ : ∀i,ContinuousAt w₂ (x i))
    (g₁ : ∀q∈D,∀y,(q,y)∈K ↔ y∈Icc (r₁ q) (r₁ q+w₁ q))
    (g₂ : ∀q∈D,∀y,(q,y)∈L ↔ y∈Icc (r₂ q) (r₂ q+w₂ q))
    (hle : ∀u : Fin n→ℝ, StrictMono u → volume (labelledFibre K u)≤volume (labelledFibre L u))
    (hlt : volume.real (labelledFibre K x)<volume.real (labelledFibre L x)) : polygonProb n K<polygonProb n L := by
  have H := (continuousAt_actual_fibre K D x hx hi r₁ w₁ hw₁ hr₁ hc₁ g₁).tendsto.eventually_lt
    (continuousAt_actual_fibre L D x hx hi r₂ w₂ hw₂ hr₂ hc₂ g₂).tendsto hlt
  have dl : ∀ᶠ u in 𝓝 x, ∀i,u i∈interior D := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.tendsto (isOpen_interior.mem_nhds (hi i))
  apply actual_strict_of_ordered_gap hK hL area h0 hfin hle (ne_of_gt ?_)
  apply Measure.measure_pos_of_mem_nhds volume (x:=x)
  filter_upwards [H,dl,locally_sorted x hx] with u h du mu
  exact ⟨mu,(ENNReal.toReal_lt_toReal (finite_graph_fibre K u r₁ w₁ (fun i=>g₁ _ (interior_subset (du i))))
    (finite_graph_fibre L u r₂ w₂ (fun i=>g₂ _ (interior_subset (du i))))).mp h⟩

/-- Product of independent *normalized Lebesgue* vertical sections, not a
uniform-measure notation standing for an unspecified conditional kernel. -/
noncomputable def ordinateLaw (x : Fin n→ℝ) (lo w : ℝ→ℝ) : Measure (Fin n→ℝ) :=
  Measure.pi (fun i=>ProbabilityTheory.cond volume (Icc (lo (x i)) (lo (x i)+w (x i))))

theorem ordinateLaw_actual_hull (K : Set Plane) (x : Fin n→ℝ) (hx : StrictMono x) (lo w : ℝ→ℝ)
    (hw : ∀i,0<w (x i)) (hg : ∀i y,(x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    (ordinateLaw x lo w).real {y | ConvexIndependent ℝ (fun i=>(x i,y i))} =
      orderTypeMass (convexOrderType n) lo w x := by
  let I := fun i : Fin n => Icc (lo (x i)) (lo (x i)+w (x i))
  have mass (i) : volume (I i)=ENNReal.ofReal (w (x i)) := by simp [I,Real.volume_Icc]
  let inst (i : Fin n) : IsProbabilityMeasure (ProbabilityTheory.cond volume (I i)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [mass]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw i))
      (by rw [mass]; exact ENNReal.ofReal_ne_top)
  let C := ∏ i,(ENNReal.ofReal (w (x i)))⁻¹
  let B := univ.pi I
  have hmB : MeasurableSet B := MeasurableSet.univ_pi (fun i=>measurableSet_Icc)
  have e : ordinateLaw x lo w=C • (volume : Measure (Fin n→ℝ)).restrict B := by
    apply Measure.pi_eq; intro s hs
    rw [Measure.smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    change C*(Measure.pi (fun _ : Fin n=>volume)) (univ.pi s ∩ univ.pi I)=_
    rw [←Set.pi_inter_distrib,Measure.pi_pi]
    have eq (i : Fin n) : (ProbabilityTheory.cond volume (I i)) (s i) =
        (ENNReal.ofReal (w (x i)))⁻¹*volume (I i∩s i) := by
      rw [ProbabilityTheory.cond_apply (show MeasurableSet (I i) from measurableSet_Icc),mass]
    change C*(∏ i,volume (s i∩I i))=∏i,(ProbabilityTheory.cond volume (I i)) (s i)
    simp only [eq,Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro i _; rw [inter_comm]
  have sect : {y : Fin n→ℝ | ConvexIndependent ℝ (fun i=>(x i,y i))} ∩ B=labelledFibre K x := by
    ext y; change (_ ∧ y∈univ.pi I) ↔ _ ∧ _
    rw [and_comm]; apply and_congr_left; intro _
    simp only [Set.mem_pi,mem_univ,true_implies,I]
    exact forall_congr' fun i=>(hg i (y i)).symm
  have C' : C.toReal=(∏i, w (x i))⁻¹ := by
    simp only [C,ENNReal.toReal_prod,ENNReal.toReal_inv,←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro i _; rw [ENNReal.toReal_ofReal (hw i).le]
  rw [measureReal_def,e,Measure.smul_apply,Measure.restrict_apply' hmB,smul_eq_mul,sect,ENNReal.toReal_mul,C']
  rw [←measureReal_def,←div_eq_inv_mul,normalized_labelledFibre_eq_cube K x hx lo w hw hg]

#print axioms ordinateLaw_actual_hull
#print axioms polygonProb_lt_of_one_fibre
#print axioms labelledFibre_eq_widths_cube
#print axioms continuousAt_normalized_labelledFibre
end
end KiwiLean.S0004.IID
