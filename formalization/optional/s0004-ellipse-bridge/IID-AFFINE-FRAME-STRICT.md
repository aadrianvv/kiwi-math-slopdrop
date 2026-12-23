# S0004: strictly checked Kiwi sources and kernel receipts

Lean 4.35.0, flags `-j1 -DwarningAsError=true --error=hasSorry`. Each source below matches its original successful compiler receipt; SHA-256 fingerprints of source, object and complete log follow. These component checks do not certify the full ellipse theorem.

## `S0004ProbGlobalCompact.lean`

Source SHA-256 `ba99becedc7a3282d2852d43dcdf667dddd9b95aaa29e70e2cf978ed70616009`, object `b2eb1046749232bb731248ef316d49bb59794d9144a297b8730fcaa599a42cb5`, log `7014183cd543b3184100a42ab85df9ca6b796a1408dcfd523445adee6dd5b10d`. Strict exit 0.

Checked: `KiwiLean.S0004.Global.compact_maximizer`, `KiwiLean.S0004.Global.radial_body_is_disk`; standard axioms only.

```lean
import AFEquality.BlaschkeSelection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Convex

/-! Hausdorff compactness for the actual iid functional. No regularity of the
boundary of the sample event is needed. A single enclosing ball cuts off the
integration; the null set is the union of pullbacks of the convex *body's*
frontier only. Original Kiwi draft, using pinned XTT Blaschke/continuity. -/
namespace KiwiLean.S0004.Global
open AFEquality Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section

abbrev Plan := Space 2
abbrev PlanBody := Body 2

def tupleSet {d n : ℕ} (T : Set (Space d)) : Set (Fin n→Space d) := univ.pi (fun _=>T)

lemma mem_tupleSet {d n : ℕ} (T : Set (Space d)) (p : Fin n→Space d) :
    p∈tupleSet T ↔ ∀ i,p i∈T := by simp [tupleSet,Set.mem_pi]

/-- The window R affects neither samples nor positions of any body contained
in that window. Outside the window it merely supplies an integrable envelope. -/
def windowMass {d n : ℕ} (R : ℝ) (E : Set (Fin n→Space d)) (K : Body d) : ℝ :=
  ∫ p in tupleSet (Metric.closedBall 0 R), (E ∩ tupleSet (K : Set (Space d))).indicator 1 p

lemma tupleSet_measurable {d n : ℕ} {S : Set (Space d)} (hS : MeasurableSet S) :
    MeasurableSet (tupleSet (n:=n) S) := MeasurableSet.univ_pi (fun _=>hS)

/-- The compact-window measure evaluates the genuine cylinder truncation of E. -/
lemma windowMass_eq {d n : ℕ} {R : ℝ} (E : Set (Fin n→Space d)) (hE : MeasurableSet E)
    (K : Body d) (hK : (K : Set (Space d))⊆closedBall 0 R) :
    windowMass R E K = volume.real (E ∩ tupleSet (K : Set (Space d))) := by
  let A:=E∩tupleSet (K : Set (Space d))
  let W:=tupleSet (n:=n) (closedBall (0 : Space d) R)
  have ma : MeasurableSet A := hE.inter (tupleSet_measurable K.isClosed.measurableSet)
  have aw : A⊆W := by
    intro p hp; exact (mem_tupleSet _ _).mpr fun i=>hK ((mem_tupleSet _ _).mp hp.2 i)
  change ∫ p in W,A.indicator (1 : (Fin n→Space d)→ℝ) p = volume.real A
  simp only [integral_indicator_one ma,measureReal_def,Measure.restrict_apply ma,inter_eq_left.mpr aw]

private lemma eventually_mem_iff_of_not_boundary {d : ℕ} (K : Body d) {x : Space d}
    (hx : x∉frontier (K : Set (Space d))) : ∀ᶠ L in 𝓝 K,(x∈L ↔ x∈K) := by
  by_cases hm : x∈K
  · have hi : x∈interior (K : Set _) := by by_contra hn; exact hx ⟨subset_closure hm,hn⟩
    filter_upwards [AFEquality.eventually_mem_of_interior hi] with L hL
    simp [hm,hL]
  · have hs : IsOpen {L : Body d | x∉L} := (AFEquality.isClosed_bodies_containing x).isOpen_compl
    filter_upwards [hs.mem_nhds hm] with L hL
    simp [hm,show x∉L from hL]

/-- Normalized iid conditional probability is therefore Hausdorff continuous
on each fixed-positive-volume class, for an arbitrary measurable event E. -/
theorem continuous_windowMass {d n : ℕ} (R : ℝ) (E : Set (Fin n→Space d)) (hE : MeasurableSet E) :
    Continuous (windowMass R E) := by
  classical
  rw [continuous_iff_continuousAt]
  intro K
  let W:=tupleSet (n:=n) (closedBall (0:Space d) R)
  let μ : Measure (Fin n→Space d):=volume.restrict W
  have hw : IsCompact W:=isCompact_univ_pi (fun _=>isCompact_closedBall _ _)
  let _ : IsFiniteMeasure μ := ⟨by simpa [μ] using hw.measure_lt_top (μ:=volume)⟩
  let f (L : Body d) := (E∩tupleSet (n:=n) (L:Set (Space d))).indicator (1 : (Fin n→Space d)→ℝ)
  change Tendsto (fun L=>∫ p,f L p ∂μ) (𝓝 K) (𝓝 (∫ p,f K p ∂μ))
  apply tendsto_integral_filter_of_norm_le_const
  · exact .of_forall fun L=>(measurable_one.indicator (hE.inter (tupleSet_measurable L.isClosed.measurableSet))).aestronglyMeasurable
  · refine ⟨1,.of_forall fun L=>.of_forall fun p=>?_⟩
    by_cases h:p∈E∩tupleSet (L:Set (Space d)) <;> simp [f,h]
  · have hv : ∀ᵐ z : Space d ∂volume,z∉frontier (K:Set (Space d)) :=
      compl_mem_ae_iff.mpr (K.convex.addHaar_frontier volume)
    have hp : ∀ᵐ p : Fin n→Space d ∂μ, ∀ i,p i∉frontier (K:Set (Space d)) := by
      apply ae_restrict_of_ae
      apply ae_all_iff.mpr
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n=> (volume:Measure (Space d))) (i:=i)).eventually hv
    filter_upwards [hp] with p hp
    have H := Filter.eventually_all.mpr fun i => eventually_mem_iff_of_not_boundary K (hp i)
    apply tendsto_const_nhds.congr'
    filter_upwards [H] with L hL
    have eq : p∈tupleSet (L:Set (Space d)) ↔ p∈tupleSet (K:Set (Space d)) := by
      rw [mem_tupleSet,mem_tupleSet]; exact forall_congr' hL
    by_cases h:p∈E∩tupleSet (K:Set (Space d))
    · have h':p∈E∩tupleSet (L:Set (Space d)):=⟨h.1,eq.mpr h.2⟩; simp [f,h,h']
    · have h':p∉E∩tupleSet (L:Set (Space d)):=fun h'=>h ⟨h'.1,eq.mp h'.2⟩; simp [f,h,h']

/-- A fixed-area family in an enclosing disk is already compact. No maximal
triangle, affine selection, or separating-body theorem is required. -/
def compactClass (R A : ℝ) : Set PlanBody := {K | (K:Set Plan)⊆closedBall 0 R} ∩ {K | bodyVolume K=A}

theorem isCompact_class (R A : ℝ) : IsCompact (compactClass R A) :=
  (isCompact_bodies_subset (isCompact_closedBall (0:Plan) R)).inter_right
    (isClosed_eq (continuous_bodyVolume 2) continuous_const)

def trueSampleMass {n : ℕ} (E : Set (Fin n→Plan)) (K : PlanBody) : ℝ :=
  volume.real (E∩tupleSet (K:Set Plan))

/-- Maximize the actual, non-cutoff event mass over every body of the same
area in the common enclosing disk. Division by A^n is common and positive. -/
theorem compact_maximizer {n : ℕ} (R : ℝ) (K : PlanBody) (hK : (K:Set Plan)⊆closedBall 0 R)
    (E : Set (Fin n→Plan)) (hE : MeasurableSet E) :
    ∃ L∈compactClass R (bodyVolume K), ∀ M∈compactClass R (bodyVolume K),trueSampleMass E M≤trueSampleMass E L := by
  let C:=compactClass R (bodyVolume K)
  have hn : C.Nonempty:=⟨K,hK,rfl⟩
  obtain ⟨L,hL,hmax⟩:=(isCompact_class R (bodyVolume K)).exists_isMaxOn hn (continuous_windowMass R E hE).continuousOn
  refine ⟨L,hL,fun M hM=>?_⟩
  simp only [trueSampleMass]
  rw [←windowMass_eq E hE M hM.1,←windowMass_eq E hE L hL.1]
  exact hmax hM

/-- A compact convex body invariant under every origin-line reflection is the
entire disk, not just a set that is almost everywhere radial. -/
theorem radial_body_is_disk (K : PlanBody)
    (hr : ∀ (u p : Plan),p∈K→(ℝ ∙ u)ᗮ.reflection p∈K) :
    ∃ R : ℝ,0≤R ∧ (K:Set Plan)=closedBall 0 R := by
  obtain ⟨v,hv,hm⟩:=K.isCompact.exists_isMaxOn K.nonempty continuous_norm.continuousOn
  refine ⟨‖v‖,norm_nonneg _,subset_antisymm (fun p hp=>mem_closedBall_zero_iff.mpr (hm hp)) ?_⟩
  rw [←convexHull_sphere_eq_closedBall (0:Plan) (norm_nonneg v)]
  apply convexHull_min _ K.convex
  intro p hp
  have e : ‖v‖=‖p‖:=(mem_sphere_zero_iff_norm.mp hp).symm
  change p∈K
  simpa only [Submodule.reflection_sub e] using hr (v-p) v hv

#print axioms compact_maximizer
#print axioms radial_body_is_disk
end
end KiwiLean.S0004.Global
```

## `S0004ProbSymmetral.lean`

Source SHA-256 `9f66b201cb8cfff50395915dbbe8ba7804e95f5d0c96963a2edcd5e26771a147`, object `2882c9f828947256cdb5b3e0f49ebfdb23fd46c1209fffc664e12a61d31793b3`, log `9a3249685352952f30fd31a6b1abee5ebd80619aeb4b3891d179530e98d4920d`. Strict exit 0.

Checked: `KiwiLean.S0004.Chords.area_centered`, `KiwiLean.S0004.Chords.centered_subset_disk`, `KiwiLean.S0004.Chords.oblique_preserves`; standard axioms only.

```lean
import S0004ProbChordProfiles

/-! Centering actual vertical chords, extending the induced reflection across
possibly flat end faces, and detecting nonaffine interior midpoint graphs. -/
namespace KiwiLean.S0004.Chords
open Set Filter MeasureTheory
open scoped Topology
open KiwiLean.S0004.IID
noncomputable section

abbrev Cart := ℝ×ℝ
private def deck (K : CartBody) : Set (Cart×Cart) :=
  ((K:Set Cart) ×ˢ (K:Set Cart)) ∩ {z | z.1.1=z.2.1}
private def flatten (z : Cart×Cart) : Cart := (z.1.1,(z.1.2-z.2.2)/2)

/-- The symmetral is a linear image of a *compact* convex set of pairs that
have the same x coordinate. Thus no endpoint-continuity of the width
function is required to prove closedness. -/
def centered (K : CartBody) : CartBody where
  carrier:=flatten '' deck K
  convex' := by
    rintro p ⟨⟨a,b⟩,hp,rfl⟩ q ⟨⟨c,d⟩,hq,rfl⟩ u v hu hv hs
    refine ⟨(u • a+v • c,u • b+v • d),⟨⟨K.convex hp.1.1 hq.1.1 hu hv hs,K.convex hp.1.2 hq.1.2 hu hv hs⟩,?_⟩,?_⟩
    · change u*a.1+v*c.1=u*b.1+v*d.1; rw [show a.1=b.1 from hp.2,show c.1=d.1 from hq.2]
    · apply Prod.ext
      · rfl
      · change (u*a.2+v*c.2-(u*b.2+v*d.2))/2=u*((a.2-b.2)/2)+v*((c.2-d.2)/2); ring
  isCompact' := ((K.isCompact.prod K.isCompact).inter_right (isClosed_eq (by fun_prop) (by fun_prop))).image (by unfold flatten; fun_prop)
  nonempty' := by obtain ⟨a,ha⟩:=K.nonempty; exact ⟨_,⟨(a,a),⟨⟨ha,ha⟩,rfl⟩,rfl⟩⟩

lemma centered_mem (K : CartBody) (x v : ℝ) :
    (x,v)∈centered K ↔ x∈domain K ∧ -halfWidth (upper K) (negLower K) x≤v ∧ v≤halfWidth (upper K) (negLower K) x := by
  constructor
  · rintro ⟨⟨⟨u,a⟩,⟨w,b⟩⟩,⟨⟨ha,hb⟩,he⟩,hq⟩
    change u=w at he; subst w
    have ex:=show u=x from congrArg Prod.fst hq
    have ey:=show (a-b)/2=v from congrArg Prod.snd hq
    subst x; subst v
    refine ⟨⟨(u,a),ha,rfl⟩,?_⟩; unfold halfWidth
    constructor <;> linarith [le_upper ha,lower_le ha,le_upper hb,lower_le hb]
  · rintro ⟨hx,hL,hU⟩
    dsimp [halfWidth] at hL hU
    let lo:= -negLower K x
    have h0:(x,lo)∈K:=lower_mem hx
    by_cases h:0≤v
    · have h1:(x,lo+2*v)∈K := (mem_between K _ _).mpr ⟨hx,by dsimp [lo]; linarith,by dsimp [lo]; linarith⟩
      exact ⟨((x,lo+2*v),(x,lo)),⟨⟨h1,h0⟩,rfl⟩,Prod.ext rfl (by dsimp [flatten];ring)⟩
    · have h1:(x,lo-2*v)∈K := (mem_between K _ _).mpr ⟨hx,by dsimp [lo]; linarith,by dsimp [lo]; linarith⟩
      exact ⟨((x,lo),(x,lo-2*v)),⟨⟨h0,h1⟩,rfl⟩,Prod.ext rfl (by dsimp [flatten];ring)⟩

lemma centered_eq_slab (K : CartBody) : (centered K : Set Cart)=slab (domain K) (upper K) (negLower K) 0 := by
  ext ⟨x,y⟩
  change (x,y)∈centered K ↔ _
  rw [centered_mem]; simp [slab]

lemma area_centered (K : CartBody) : volume (centered K : Set Cart)=volume (K:Set Cart) := by
  rw [centered_eq_slab,←slab_original K]
  exact (slab_area_eq _ (domain_compact K).measurableSet _ _ (upper_measurable K) (negLower_measurable K) 1).symm

def cartDisk (R : ℝ) : Set Cart := {p | p.1^2+p.2^2≤R^2}

lemma centered_subset_disk {K : CartBody} {R : ℝ} (hK : (K:Set Cart)⊆cartDisk R) : (centered K : Set Cart)⊆cartDisk R := by
  rintro p ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,⟨⟨ha,hb⟩,he⟩,rfl⟩
  change x=y at he; subst y
  change x^2+((a-b)/2)^2≤R^2
  nlinarith [show x^2+a^2≤R^2 from hK ha,show x^2+b^2≤R^2 from hK hb,sq_nonneg (a+b)]

/-- If every proper ordered triple is on its interpolated chord, one common
affine function covers the entire open interval (no unproved Jensen step). -/
lemma affine_of_no_bend {A B:ℝ} (hc:A<B) (f:ℝ→ℝ)
    (h : ∀a∈Ioo A B,∀ s∈Ioo A B,∀ b∈Ioo A B,a<s→s<b→f s=chordLine a b (f a) (f b) s) :
    ∃ k l:ℝ,∀x∈Ioo A B,f x=k*x+l := by
  let u:=(2*A+B)/3; let v:=(A+2*B)/3
  have hu:u∈Ioo A B:=by dsimp [u]; constructor <;> linarith
  have hv:v∈Ioo A B:=by dsimp [v]; constructor <;> linarith
  have huv:u<v:=by dsimp [u,v]; linarith
  let k:=(f v-f u)/(v-u); let l:=f u-k*u
  have eu:f u=k*u+l:=by dsimp [l];ring
  have ev:f v=k*v+l:= by dsimp [l,k];field_simp [huv.ne'];ring
  have cross {a s b : ℝ} (ha:a∈Ioo A B) (hs:s∈Ioo A B) (hb:b∈Ioo A B) (has:a<s) (hsb:s<b) :
      (b-a)*f s=(b-s)*f a+(s-a)*f b := by
    have e:=h a ha s hs b hb has hsb
    exact (mul_comm _ _).trans ((eq_div_iff (sub_ne_zero.mpr (has.trans hsb).ne')).mp e)
  refine ⟨k,l,fun x hx=>?_⟩
  rcases lt_trichotomy x u with hxu|rfl|hux
  · have H:=cross hx hu hv hxu huv
    rw [eu,ev] at H
    apply (mul_left_injective₀ (sub_ne_zero.mpr huv.ne'))
    nlinarith only [H]
  · exact eu
  · rcases lt_trichotomy x v with hxv|rfl|hvx
    · have H:=cross hu hx hv hux hxv; rw [eu,ev] at H
      apply (mul_left_injective₀ (sub_ne_zero.mpr huv.ne')); nlinarith only [H]
    · exact ev
    · have H:=cross hu hv hx huv hvx; rw [eu,ev] at H
      apply (mul_left_injective₀ (sub_ne_zero.mpr huv.ne')); nlinarith only [H]

def oblique (k l : ℝ) (p:Cart) : Cart := (p.1,2*(k*p.1+l)-p.2)

lemma oblique_invol (k l : ℝ) (p:Cart) : oblique k l (oblique k l p)=p := by ext <;> simp [oblique]

lemma interior_fst {K : CartBody} {p:Cart} (hp:p∈interior (K:Set Cart)) : p.1∈Ioo (leftEnd K) (rightEnd K) := by
  have hi : p.1∈interior (domain K):=mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset ((isOpenMap_fst _ isOpen_interior).mem_nhds ⟨p,hp,rfl⟩) (Set.image_mono interior_subset)
  simpa [domain_eq,interior_Icc] using hi

/-- Affineness is required only on the *open* projection. A flat vertical end
face is recovered by the closedness of the entire reflected body. -/
theorem oblique_preserves (K : CartBody) (hI:(interior (K:Set Cart)).Nonempty)
    (k l:ℝ) (hc:∀x∈Ioo (leftEnd K) (rightEnd K),midChord (upper K) (negLower K) x=k*x+l) :
    oblique k l '' (K:Set Cart)=(K:Set Cart) := by
  have in0 : interior (K:Set Cart)⊆(oblique k l) ⁻¹' (K:Set Cart) := by
    rintro ⟨x,y⟩ hp
    have H:=hc x (interior_fst hp)
    have hb:=(mem_between K x y).mp (interior_subset hp)
    apply (mem_between K x _).mpr
    unfold midChord at H
    exact ⟨hb.1,by linarith [hb.2.2],by linarith [hb.2.1]⟩
  have e:=K.convex.closure_interior_eq_closure_of_nonempty_interior hI
  have hfull:(K:Set Cart)⊆oblique k l ⁻¹' (K:Set Cart) := by
    have hc : Continuous (oblique k l) := by unfold oblique; fun_prop
    calc
      (K:Set Cart) = closure (interior (K:Set Cart)) := (e.trans K.isClosed.closure_eq).symm
      _ ⊆ _ := closure_minimal in0 (K.isClosed.preimage hc)
  refine subset_antisymm (Set.image_subset_iff.mpr hfull) (fun p hp=>?_)
  exact ⟨oblique k l p,hfull hp,oblique_invol k l p⟩

#print axioms area_centered
#print axioms centered_subset_disk
#print axioms oblique_preserves
end
end KiwiLean.S0004.Chords
```

## `S0004ProbOrbit.lean`

Source SHA-256 `38868b490f3b5521587545e3e022914b9690a2f530b95a7289f6763ab39fa8e5`, object `2dcc3ad54335284f5e08e847bff13f8df87976b53aab376dae44ee8dc24366cb`, log `a5f748a7e0783fa007d2a510c350a1a40be16a1e21b90a92a87de613cb62151d`. Strict exit 0.

Checked: `KiwiLean.S0004.Global.minimum_affine_frame`, `KiwiLean.S0004.Global.affApply_preserving`; standard axioms only.

```lean
import S0004ProbGlobalCompact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Independent
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic

/-! Area-preserving affine orbit compactness needs neither John ellipsoids nor
covariance normalization. If B(q,r) is contained in K and A K + b lies in B_R,
then ||A|| ≤ 2R/r by testing two points; next ||b|| ≤ R + ||A|| ||q||.
The determinant level set is closed in its finite-dimensional parameter space. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section

abbrev AffParam := (Plan →L[ℝ] Plan) × Plan

def affApply (P : AffParam) (x : Plan) : Plan := P.1 x + P.2

def affMap (P : AffParam) : Plan →ᵃ[ℝ] Plan where
  toFun := affApply P
  linear := P.1.toLinearMap
  map_vadd' p v := by simp [affApply,vadd_eq_add,map_add,add_assoc]

def composeParam (P Q : AffParam) : AffParam := (P.1.comp Q.1,P.1 Q.2+P.2)

lemma compose_apply (P Q : AffParam) (x : Plan) :
    affApply (composeParam P Q) x = affApply P (affApply Q x) := by simp [affApply,composeParam,map_add,add_assoc]

lemma compose_det (P Q : AffParam) : (composeParam P Q).1.det = P.1.det*Q.1.det :=
  LinearMap.det_comp _ _

def affImage (P : AffParam) (K : PlanBody) : PlanBody :=
  ⟨affApply P '' (K:Set Plan), K.convex.affine_image (affMap P),
    K.isCompact.image (P.1.continuous.add continuous_const),K.nonempty.image _⟩

@[simp] lemma affImage_comp (P Q : AffParam) (K : PlanBody) :
    affImage (composeParam P Q) K = affImage P (affImage Q K) := by
  apply SetLike.ext'; change affApply (composeParam P Q) '' _ = affApply P '' (affApply Q '' _)
  rw [Set.image_image]; congr 1; funext x; exact compose_apply P Q x

/-- A bounded slice of the actual entire affine orbit, not just of shears in
one coordinate chart. -/
def orbitParams (R : ℝ) (K : PlanBody) : Set AffParam :=
  {P | |P.1.det|=1 ∧ ∀ x∈K,affApply P x∈closedBall (0:Plan) R}

lemma orbitParams_closed (R : ℝ) (K : PlanBody) : IsClosed (orbitParams R K) := by
  have e : orbitParams R K = {P:AffParam| |P.1.det|=1} ∩ ⋂ x∈(K:Set Plan), {P|affApply P x ∈closedBall 0 R} := by
    ext P; simp [orbitParams]
  rw [e]
  refine (isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_fst).abs continuous_const).inter ?_
  apply isClosed_iInter; intro x; apply isClosed_iInter; intro hx
  exact isClosed_closedBall.preimage (by unfold affApply; fun_prop)

lemma exists_inner_ball (K : PlanBody) (hK : 0<bodyVolume K) :
    ∃ (q : Plan) (r : ℝ),0<r ∧ closedBall q r⊆(K:Set Plan) := by
  have hn : (interior (K:Set Plan)).Nonempty := by
    by_contra ht
    have he:interior (K:Set Plan)=∅:=not_nonempty_iff_eq_empty.mp ht
    have f : (K:Set Plan)⊆frontier (K:Set Plan) := by intro x hx; exact ⟨subset_closure hx,by simp [he]⟩
    have hz:=measure_mono_null f (K.convex.addHaar_frontier volume)
    simp [bodyVolume,measureReal_def,hz] at hK
  obtain ⟨q,hq⟩ := hn
  obtain ⟨r,hr,hin⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  exact ⟨q,r,hr,hin⟩

private lemma operator_bound (P : AffParam) (K : PlanBody) {R r : ℝ} (q : Plan)
    (hr : 0<r) (hq : closedBall q r⊆(K:Set Plan)) (h : P∈orbitParams R K) :
    ‖P.1‖≤2*R/r := by
  have hqK : q∈K := hq (mem_closedBall_self hr.le)
  have hqR := mem_closedBall_zero_iff.mp (h.2 q hqK)
  have hR : 0≤R:=(norm_nonneg _).trans hqR
  apply P.1.opNorm_le_bound (by positivity)
  intro x
  by_cases hx:x=0
  · simp [hx]
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  let t:=r/‖x‖
  have ht:0<t:=div_pos hr hn
  have htx:‖t • x‖=r:=by rw [norm_smul,Real.norm_of_nonneg ht.le]; dsimp [t]; field_simp
  have hxK : q+t • x∈K:= hq (by simp [mem_closedBall,dist_eq_norm,htx])
  have hxR := mem_closedBall_zero_iff.mp (h.2 _ hxK)
  have eq : affApply P (q+t • x)-affApply P q=t • (P.1 x) := by simp [affApply,map_add,map_smul]
  have HB : t*‖P.1 x‖ ≤ 2*R := calc
    _ = ‖t • (P.1 x)‖ := by rw [norm_smul,Real.norm_of_nonneg ht.le]
    _ ≤ _ := by rw [←eq]; exact (norm_sub_le _ _).trans (by linarith)
  dsimp [t] at HB
  field_simp [hn.ne'] at HB
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).mpr
  ring_nf at HB ⊢; linarith

/-- The area-preserving affine maps whose images of K stay in the window
are compact as true affine-map parameters. -/
theorem isCompact_orbitParams (R : ℝ) (K : PlanBody) (hK : 0<bodyVolume K) : IsCompact (orbitParams R K) := by
  obtain ⟨q,r,hr,hq⟩:=exists_inner_ball K hK
  let M:=2*R/r
  apply Metric.isCompact_of_isClosed_isBounded (orbitParams_closed R K)
  apply (Metric.isBounded_iff_subset_closedBall (0:AffParam)).mpr
  refine ⟨max M (R+M*‖q‖),?_⟩
  intro P hP
  have hA:=operator_bound P K q hr hq hP
  have hqR:=mem_closedBall_zero_iff.mp (hP.2 q (hq (mem_closedBall_self hr.le)))
  have hAq:=P.1.le_opNorm q
  have hid : P.2 = affApply P q-P.1 q := by simp [affApply]
  have hb : ‖P.2‖≤R+M*‖q‖ := calc
    _=‖affApply P q-P.1 q‖:=congrArg norm hid
    _≤_ := (norm_sub_le _ _).trans (add_le_add hqR (hAq.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))))
  exact mem_closedBall_zero_iff.mpr (max_le_max hA hb)

def frameMoment (K : PlanBody) (P : AffParam) : ℝ := ∫ x in (K:Set Plan), ‖affApply P x‖^2

/-- Integration takes place over the original K; no continuity of Hausdorff
volume for a second-moment density is needed. -/
lemma continuousOn_frameMoment (R : ℝ) (K : PlanBody) : ContinuousOn (frameMoment K) (orbitParams R K) := by
  intro P hP
  let μ : Measure Plan:=volume.restrict (K:Set Plan)
  let _ : IsFiniteMeasure μ := ⟨by simpa [μ] using K.isCompact.measure_lt_top (μ:=volume)⟩
  change Tendsto (fun Q=>∫ x,‖affApply Q x‖^2 ∂μ) (𝓝[orbitParams R K] P) (𝓝 (∫ x,‖affApply P x‖^2 ∂μ))
  apply tendsto_integral_filter_of_norm_le_const
  · exact .of_forall fun Q=>(show Continuous (fun x=>‖affApply Q x‖^2) from by unfold affApply; fun_prop).aestronglyMeasurable
  · refine ⟨R^2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with Q hQ
    filter_upwards [ae_restrict_mem K.isClosed.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hQ.2 x hx)) 2
  · exact .of_forall fun x=>(show Continuous (fun Q : AffParam=>‖affApply Q x‖^2) from by unfold affApply; fun_prop).continuousWithinAt

lemma identity_mem_orbit {R : ℝ} (K : PlanBody) (hK : (K:Set Plan)⊆closedBall 0 R) :
    ((ContinuousLinearMap.id ℝ Plan,0):AffParam) ∈ orbitParams R K := by
  refine ⟨by change |LinearMap.det (LinearMap.id : Plan →ₗ[ℝ] Plan)| = 1; simp, fun x hx=>?_⟩
  simpa [affApply] using hK hx

theorem minimum_affine_frame {R : ℝ} (K : PlanBody) (ha : 0<bodyVolume K) (hK : (K:Set Plan)⊆closedBall 0 R) :
    ∃ P∈orbitParams R K, ∀ Q∈orbitParams R K,frameMoment K P≤frameMoment K Q :=
  (isCompact_orbitParams R K ha).exists_isMinOn ⟨_,identity_mem_orbit K hK⟩ (continuousOn_frameMoment R K)

lemma affApply_injective {P : AffParam} (hd : P.1.det≠0) : Function.Injective (affApply P) := by
  intro a b hab
  apply (P.1.toContinuousLinearEquivOfDetNeZero hd).injective
  exact add_right_cancel hab

lemma affApply_preserving (P : AffParam) (hd : |P.1.det|=1) : MeasurePreserving (affApply P) volume volume := by
  have hne : P.1.det ≠ 0 := by intro he; simp [he] at hd
  have hLin : MeasurePreserving P.1 (volume:Measure Plan) volume := by
    refine ⟨P.1.continuous.measurable,?_⟩
    change |LinearMap.det P.1.toLinearMap| = 1 at hd
    simpa [abs_inv,hd] using Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f:=P.1.toLinearMap) hne
  exact (measurePreserving_add_right volume P.2).comp hLin

lemma affine_convexIndependent {ι : Type*} (P : AffParam) (hd : P.1.det≠0) (p : ι→Plan) :
    ConvexIndependent ℝ (affApply P ∘ p) ↔ ConvexIndependent ℝ p := by
  have h := affApply_injective hd
  have mem (s:Set ι) (i:ι) : affApply P (p i)∈convexHull ℝ ((affApply P ∘ p) '' s) ↔ p i∈convexHull ℝ (p '' s) := by
    change (affMap P) (p i) ∈ convexHull ℝ ((fun j=> (affMap P) (p j)) '' s) ↔ _
    rw [←Set.image_image (affMap P) p s,←(affMap P).image_convexHull]
    exact h.mem_set_image
  exact ⟨fun h₀ s i hi=>h₀ s i ((mem s i).mpr hi),fun h₀ s i hi=>h₀ s i ((mem s i).mp hi)⟩

#print axioms minimum_affine_frame
#print axioms affApply_preserving
end
end KiwiLean.S0004.Global
```

## `S0004ProbFrameRigidity.lean`

Source SHA-256 `19f4d624a2f5c5b9bf7b56152b5036749a2dde081875c0bb815bf318d459f1c3`, object `85f70fa3da24f8851339c4122fc4e78591f96d78c203282fcf499bc9980c4680`, log `51327759e957124cbf2db9806e46360257dae1a8f0c06f167cd188785f93ad01`. Strict exit 0.

Checked: `KiwiLean.S0004.Global.optimal_oblique_reflection_is_orthogonal`; standard axioms only.

```lean
import S0004ProbOrbit
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Strict convexity of the actual integrated polar inertia along a surviving
unimodular chord in the affine orbit. If c is affine, the oblique reflection
F(x,y)=(x,2c(x)-y) preserves the maximizing body. Its orthogonal reflection
rF is an area-preserving shear and has the same integrated inertia. So does
the identity before symmetrization, but their midpoint (x,y-c(x)) can tie only
when both affine maps agree on the entire body. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section

def midParam (P Q : AffParam) : AffParam := ((2:ℝ)⁻¹ • (P.1+Q.1),(2:ℝ)⁻¹ • (P.2+Q.2))

lemma mid_apply (P Q : AffParam) (x : Plan) : affApply (midParam P Q) x = (2:ℝ)⁻¹ • (affApply P x+affApply Q x) := by
  simp [affApply,midParam,smul_add]; abel

private lemma integrable_frame (K : PlanBody) (P : AffParam) :
    IntegrableOn (fun x=>‖affApply P x‖^2) (K:Set Plan) volume :=
  (show Continuous (fun x=>‖affApply P x‖^2) from by unfold affApply; fun_prop).continuousOn.integrableOn_compact K.isCompact

lemma inertia_gap_identity (K : PlanBody) (P Q : AffParam) :
    4*frameMoment K (midParam P Q) + ∫ x in (K:Set Plan), ‖affApply P x-affApply Q x‖^2 =
      2*(frameMoment K P+frameMoment K Q) := by
  let d (x : Plan) := ‖affApply P x-affApply Q x‖^2
  have hd : IntegrableOn d (K:Set Plan) volume :=
    (show Continuous d from by unfold d affApply; fun_prop).continuousOn.integrableOn_compact K.isCompact
  have pt (x:Plan) : 4*‖affApply (midParam P Q) x‖^2+d x = 2*(‖affApply P x‖^2+‖affApply Q x‖^2) := by
    rw [mid_apply,norm_smul]; dsimp [d]; norm_num
    nlinarith [parallelogram_law_with_norm ℝ (affApply P x) (affApply Q x)]
  have iP:=integrable_frame K P; have iQ:=integrable_frame K Q; have iM:=integrable_frame K (midParam P Q)
  unfold frameMoment
  change 4*(∫ x in (K:Set Plan),‖affApply (midParam P Q) x‖^2)+(∫ x in (K:Set Plan),d x)=_
  rw [←integral_const_mul,←integral_add (iM.const_mul _) hd,←integral_add iP iQ,←integral_const_mul]
  exact integral_congr_ae (.of_forall pt)

/-- Actual pointwise equality on the entire original body, not merely an a.e.
identity. The positive-area assumption makes K the closure of its interior. -/
theorem minimum_frame_chord_rigidity (K : PlanBody) (hvol : 0<bodyVolume K) (P Q : AffParam)
    (he : frameMoment K P=frameMoment K Q) (hm : frameMoment K P≤frameMoment K (midParam P Q)) :
    Set.EqOn (affApply P) (affApply Q) (K:Set Plan) := by
  let d (x : Plan) := ‖affApply P x-affApply Q x‖^2
  have hd : IntegrableOn d (K:Set Plan) volume :=
    (show Continuous d from by unfold d affApply; fun_prop).continuousOn.integrableOn_compact K.isCompact
  have hn : ∀ᵐ x ∂volume.restrict (K:Set Plan),0≤d x:=.of_forall fun x=>sq_nonneg _
  have hg:=inertia_gap_identity K P Q
  have hz : (∫ x in (K:Set Plan),d x)=0 := by
    change 4 * _ + (∫x in (K:Set Plan),d x) = _ at hg
    linarith [integral_nonneg_of_ae hn]
  have heq : affApply P =ᵐ[volume.restrict (K:Set Plan)] affApply Q := by
    filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae hn hd).mp hz] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [d] using (show d x=0 from hx)))
  obtain ⟨q,r,hr,hq⟩:=exists_inner_ball K hvol
  have hI : (interior (K:Set Plan)).Nonempty:=⟨q,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (closedBall_mem_nhds q hr) hq)⟩
  apply Measure.eqOn_of_ae_eq heq (by unfold affApply; fun_prop) (by unfold affApply; fun_prop)
  rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hI]
  exact subset_closure

lemma affApply_embedding (P : AffParam) (hd : P.1.det≠0) : MeasurableEmbedding (affApply P) := by
  let e:= (P.1.toContinuousLinearEquivOfDetNeZero hd).toHomeomorph.trans (Homeomorph.addRight P.2)
  exact e.measurableEmbedding

lemma frameMoment_eq_image_inertia (K : PlanBody) (P : AffParam) (hd : |P.1.det|=1) :
    frameMoment K P = ∫ y in (affImage P K : Set Plan),‖y‖^2 := by
  have hn:P.1.det≠0:=by intro he; simp [he] at hd
  exact ((affApply_preserving P hd).setIntegral_image_emb (affApply_embedding P hn) (fun y=>‖y‖^2) (K:Set Plan)).symm

def orthParam (r : Plan ≃ₗᵢ[ℝ] Plan) : AffParam := (r.toContinuousLinearEquiv.toContinuousLinearMap,0)

@[simp] lemma orth_apply (r : Plan ≃ₗᵢ[ℝ] Plan) (p : Plan) : affApply (orthParam r) p = r p := by simp [orthParam,affApply]

lemma frameMoment_orth (r : Plan ≃ₗᵢ[ℝ] Plan) (K : PlanBody) (Q : AffParam) :
    frameMoment K (composeParam (orthParam r) Q)=frameMoment K Q := by
  simp [frameMoment,compose_apply]

/-- The area determinant of the midpoint is an explicit algebraic condition:
after moving into the chord chart both candidate maps differ by the shear
(x,y)→(x,y−2c(x)), whose half shear also has determinant one. No equality
case of mixed volume is used or assumed in this argument. -/
theorem optimal_oblique_reflection_is_orthogonal {R : ℝ} (K : PlanBody) (ha : 0<bodyVolume K)
    (P : AffParam) (hp : P∈orbitParams R K)
    (hmin : ∀ Q∈orbitParams R K,frameMoment K P≤frameMoment K Q)
    (r : Plan ≃ₗᵢ[ℝ] Plan) (F : AffParam) (hf : |F.1.det|=1)
    (hs : affImage F (affImage P K)=affImage P K)
    (hd : |(midParam P (composeParam (orthParam r) (composeParam F P))).1.det|=1) :
    ∀ x∈affImage P K, r (affApply F x)=x := by
  let B:=affImage P K
  let Q:=composeParam (orthParam r) (composeParam F P)
  have hQ (x:Plan) : affApply Q x=r (affApply F (affApply P x)) := by simp [Q,compose_apply]
  have hFB : ∀ x∈B,affApply F x∈B := by
    intro x hx
    change affApply F x ∈ affImage P K
    rw [← hs]
    exact ⟨x,hx,rfl⟩
  have bound : ∀ x∈B,x∈closedBall (0:Plan) R := by rintro x ⟨y,hy,rfl⟩; exact hp.2 y hy
  have hM : midParam P Q∈orbitParams R K := by
    refine ⟨hd,fun x hx=>?_⟩
    have hpB : affApply P x∈B:=⟨x,hx,rfl⟩
    have hqB : affApply Q x∈closedBall 0 R := by
      rw [mem_closedBall_zero_iff,hQ,r.norm_map]; exact mem_closedBall_zero_iff.mp (bound _ (hFB _ hpB))
    rw [mid_apply,smul_add]
    exact (convex_closedBall (0:Plan) R) (bound _ hpB) hqB (by norm_num) (by norm_num) (by norm_num)
  have hdet : |(composeParam F P).1.det|=1:=by rw [compose_det,abs_mul,hf,hp.1,one_mul]
  have he : frameMoment K Q=frameMoment K P := by
    rw [show Q=composeParam (orthParam r) (composeParam F P) from rfl,frameMoment_orth,
      frameMoment_eq_image_inertia _ _ hdet,frameMoment_eq_image_inertia _ _ hp.1,affImage_comp,hs]
  have hr:=minimum_frame_chord_rigidity K ha P Q he.symm (hmin _ hM)
  rintro _ ⟨x,hx,rfl⟩
  exact (hQ x).symm.trans (hr hx).symm

#print axioms optimal_oblique_reflection_is_orthogonal
end
end KiwiLean.S0004.Global
```

## `S0004ProbChartAlgebra.lean`

Source SHA-256 `d3eabf62ff1f746c02379e9b1f7b55b70f194a11f38463a071661b17f207e73e`, object `7e623e8490b6633f86dc68ca5b21d7a922ff6db684c62e7948ddc062ce54a2be`, log `c0081b0d8755f4b301815e55b452e797b9d5399d05dda0b2f96143f7627b1c25`. Strict exit 0.

Checked: `KiwiLean.S0004.Global.minimizing_body_axis_symmetric`; standard axioms only.

```lean
import S0004ProbFrameRigidity
import S0004ProbSymmetral
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Genuine rotating chord charts. The orthogonal reflection, oblique affine
reflection and half-shear all use the same chart. Computation of the latter's
determinant closes the algebraic hypothesis in the variational rigidity step. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped Topology RealInnerProductSpace
noncomputable section

def cartCoords : Plan ≃L[ℝ] Cart :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

def coords (e : Plan≃ₗᵢ[ℝ]Plan) : Plan≃L[ℝ]Cart := e.toContinuousLinearEquiv.trans cartCoords

lemma coords_apply (e : Plan≃ₗᵢ[ℝ]Plan) (p:Plan) : coords e p=((e p) 0,(e p) 1) := rfl

lemma coords_preserving (e : Plan≃ₗᵢ[ℝ]Plan) : MeasurePreserving (coords e) volume volume :=
  ((volume_preserving_piFinTwo (fun _ : Fin 2=>ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))).comp e.measurePreserving

lemma coords_norm (e : Plan≃ₗᵢ[ℝ]Plan) (p:Plan) : (coords e p).1^2+(coords e p).2^2=‖p‖^2 := by
  rw [←e.norm_map p,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]; rfl

def chartBody (e : Plan≃ₗᵢ[ℝ]Plan) (K : PlanBody) : CartBody :=
  ⟨coords e '' (K:Set Plan),K.convex.linear_image (coords e).toLinearMap,K.isCompact.image (coords e).continuous,K.nonempty.image _⟩

def unchart (e : Plan≃ₗᵢ[ℝ]Plan) (C : CartBody) : PlanBody :=
  ⟨(coords e).symm '' (C:Set Cart),C.convex.linear_image (coords e).symm.toLinearMap,C.isCompact.image (coords e).symm.continuous,C.nonempty.image _⟩

@[simp] lemma unchart_chart (e : Plan≃ₗᵢ[ℝ]Plan) (K : PlanBody) : unchart e (chartBody e K)=K := by
  apply SetLike.ext'; change (coords e).symm '' (coords e '' _) = _; simp
@[simp] lemma chart_unchart (e : Plan≃ₗᵢ[ℝ]Plan) (C : CartBody) : chartBody e (unchart e C)=C := by
  apply SetLike.ext'; change coords e '' ((coords e).symm '' _) = _; simp

lemma chart_volume (e : Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) : volume (chartBody e K:Set Cart)=volume (K:Set Plan) := by
  have h:=(coords_preserving e).measure_preimage (s:=(chartBody e K:Set Cart)) (chartBody e K).isClosed.measurableSet.nullMeasurableSet
  change volume ((coords e) ⁻¹' (coords e '' (K:Set Plan)))=volume (chartBody e K:Set Cart) at h
  simpa [(coords e).injective.preimage_image] using h.symm

lemma chart_disk {R:ℝ} (hR:0≤R) (e : Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) :
    (chartBody e K : Set Cart)⊆cartDisk R ↔ (K:Set Plan)⊆closedBall (0:Plan) R := by
  constructor
  · intro h p hp
    have H:=show (coords e p).1^2+(coords e p).2^2≤R^2 from h ⟨p,hp,rfl⟩
    rw [coords_norm] at H; exact mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg _) hR).mp H)
  · rintro h _ ⟨p,hp,rfl⟩; change (coords e p).1^2+(coords e p).2^2≤R^2
    rw [coords_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (h hp)) 2

/-- Lower triangular matrix in genuine planar product coordinates. -/
def triLin (a d:ℝ) : Cart→ₗ[ℝ]Cart := (LinearMap.fst ℝ ℝ ℝ).prod (a • (LinearMap.fst ℝ ℝ ℝ)+d • (LinearMap.snd ℝ ℝ ℝ))

lemma triLin_det (a d:ℝ) : LinearMap.det (triLin a d)=d := by
  rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [triLin,LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

/-- In a rotating chord frame, (x,y)↦(x,a x+d y+b). -/
def triParam (C : Plan≃L[ℝ]Cart) (a d b:ℝ) : AffParam :=
  (C.symm.toContinuousLinearMap.comp ((triLin a d).toContinuousLinearMap.comp C.toContinuousLinearMap),C.symm (0,b))

lemma tri_apply (C : Plan≃L[ℝ]Cart) (a d b:ℝ) (p:Plan) :
    C (affApply (triParam C a d b) p)=((C p).1,a*(C p).1+d*(C p).2+b) := by
  simp [affApply,triParam,triLin]

lemma tri_det (C : Plan≃L[ℝ]Cart) (a d b:ℝ) : (triParam C a d b).1.det=d :=
  (LinearMap.det_conj (triLin a d) C.symm.toLinearEquiv).trans (triLin_det a d)

def axisReflect : Plan≃ₗᵢ[ℝ]Plan := (ℝ ∙ (EuclideanSpace.single (0:Fin 2) (1:ℝ))).reflection

def chartReflect (e : Plan≃ₗᵢ[ℝ]Plan) : Plan≃ₗᵢ[ℝ]Plan := (e.trans axisReflect).trans e.symm

lemma axisReflect_cart (p:Plan) : cartCoords (axisReflect p)=((cartCoords p).1,-(cartCoords p).2) := by
  change (axisReflect p 0,axisReflect p 1)=(p 0,-p 1)
  rw [axisReflect,Submodule.reflection_singleton_apply]
  ext <;> simp [EuclideanSpace.inner_single_left]; ring

lemma reflect_cart (e : Plan≃ₗᵢ[ℝ]Plan) (p:Plan) : coords e (chartReflect e p)=((coords e p).1,-(coords e p).2) := by
  simpa [coords,chartReflect] using axisReflect_cart (e p)

/-- Computing both the value at zero and the linear action recovers affine
map parameters; this permits determinant transport without a matrix basis
change for the midpoint. -/
private lemma param_ext (P Q : AffParam) (h : ∀x,affApply P x=affApply Q x) : P=Q := by
  have t:P.2=Q.2:=by simpa [affApply] using (h 0)
  apply Prod.ext _ t
  apply ContinuousLinearMap.ext; intro x
  have v:=h x; unfold affApply at v; rw [t] at v; exact add_right_cancel v

lemma half_reflection_shear (e : Plan≃ₗᵢ[ℝ]Plan) (k l:ℝ) (P : AffParam) :
    midParam P (composeParam (orthParam (chartReflect e)) (composeParam (triParam (coords e) (2*k) (-1) (2*l)) P))=
      composeParam (triParam (coords e) (-k) 1 (-l)) P := by
  apply param_ext; intro p
  apply (coords e).injective
  simp only [mid_apply,compose_apply,orth_apply,map_smul,map_add,reflect_cart,tri_apply]
  apply Prod.ext <;> simp <;> ring

lemma oblique_chart_symmetry (e : Plan≃ₗᵢ[ℝ]Plan) (B : PlanBody) (k l:ℝ)
    (h : oblique k l '' (chartBody e B : Set Cart)=(chartBody e B:Set Cart)) :
    affImage (triParam (coords e) (2*k) (-1) (2*l)) B=B := by
  apply SetLike.ext'; apply (coords e).injective.image_injective
  change coords e '' (affApply _ '' (B:Set Plan)) = coords e '' (B:Set Plan)
  calc _ = oblique k l '' (chartBody e B:Set Cart) := by
          rw [image_image,show (chartBody e B:Set Cart)=coords e '' (B:Set Plan) from rfl,image_image]
          congr 1; funext p; rw [tri_apply]; unfold oblique; ext <;> simp; ring
       _ = _ := h

/-- For an actual oblique affine midpoint reflection the midpoint determinant
hypothesis of `optimal_oblique_reflection_is_orthogonal` is now proved. -/
theorem minimizing_body_axis_symmetric {R:ℝ} (K:PlanBody) (ha:0<bodyVolume K) (P:AffParam)
    (hp:P∈orbitParams R K) (hmin:∀Q∈orbitParams R K,frameMoment K P≤frameMoment K Q)
    (e : Plan≃ₗᵢ[ℝ]Plan) (k l:ℝ)
    (hF:oblique k l '' (chartBody e (affImage P K):Set Cart)=(chartBody e (affImage P K):Set Cart)) :
    ∀ x∈affImage P K,chartReflect e x∈affImage P K := by
  let r:=chartReflect e; let F:=triParam (coords e) (2*k) (-1) (2*l)
  have hf:|F.1.det|=1:=by simp [F,tri_det]
  have he:=oblique_chart_symmetry e (affImage P K) k l hF
  have hm:|(midParam P (composeParam (orthParam r) (composeParam F P))).1.det|=1:=by
    rw [show midParam P (composeParam (orthParam r) (composeParam F P))=_ from half_reflection_shear e k l P,
      compose_det,tri_det,one_mul,hp.1]
  have h:=optimal_oblique_reflection_is_orthogonal K ha P hp hmin r F hf he hm
  intro x hx
  have hFx:affApply F x∈affImage P K:=he ▸ (show affApply F x∈affImage F (affImage P K) from ⟨x,hx,rfl⟩)
  have hrr (p:Plan) : r (r p)=p:=by
    apply (coords e).injective; simp [r,reflect_cart]
  have id:=congrArg r (h x hx)
  rw [hrr] at id
  exact id ▸ hFx

#print axioms minimizing_body_axis_symmetric
end
end KiwiLean.S0004.Global
```

## `S0004ProbScore.lean`

Source SHA-256 `2db8e9b3c824e13dd3ad919d9c36f84ec7e276510098e9c3cbab352a2f81ce5e`, object `0adcc13912160e98712f44f7a31f4d8dbc68e535f5108d9ec25e9826e91e0d9e`, log `516ba723170d61d6173d1ddedf37a3ae8b92ab38f747ea369e809aa156816d3c`. Strict exit 0.

Checked: `KiwiLean.S0004.Global.chart_score`, `KiwiLean.S0004.Global.chartSteiner_class`; standard axioms only.

```lean
import S0004ProbChartAlgebra

/-! Transfer the genuine iid ordinate law to the same Euclidean body score
used by compact maximization and affine-orbit normalization. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped Topology ENNReal
open KiwiLean.S0004.IID
noncomputable section

abbrev event {V:Type*} [AddCommGroup V] [Module ℝ V] (n:ℕ) : Set (Fin n→V) := {p|ConvexIndependent ℝ p}

lemma convex_independence_preserved {V W ι:Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f:V→ᵃ[ℝ]W) (hf:Function.Injective f) (p:ι→V) :
    ConvexIndependent ℝ (f∘p) ↔ ConvexIndependent ℝ p := by
  have hz (s:Set ι) (i:ι) : f (p i)∈convexHull ℝ ((f∘p) '' s) ↔ p i∈convexHull ℝ (p '' s) := by
    change f (p i) ∈ convexHull ℝ ((fun j=>f (p j)) '' s) ↔ _
    rw [←image_image f p s,←f.image_convexHull]; exact hf.mem_set_image
  exact ⟨fun h s i hp=>h s i ((hz s i).mpr hp),fun h s i hp=>h s i ((hz s i).mp hp)⟩

private lemma transfer_event_mass {V W:Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [MeasureSpace V] [MeasureSpace W] [SigmaFinite (volume:Measure W)] [SigmaFinite (volume:Measure V)] (n:ℕ)
    (f:V→ᵃ[ℝ]W) (hf:Function.Injective f) (hvol:MeasurePreserving f volume volume) (K:Set V)
    (hm:MeasurableSet ((event (V:=W) n) ∩ univ.pi (fun _=>f '' K))) :
    volume (event n ∩ univ.pi (fun _=>f '' K))=volume (event n ∩ univ.pi (fun _=>K)) := by
  have T:=volume_preserving_pi (α':=fun _:Fin n=>V) (β':=fun _=>W) (f:=fun _=>f) (fun _=>hvol)
  rw [←T.measure_preimage hm.nullMeasurableSet]
  congr 1; ext p
  change (ConvexIndependent ℝ (f ∘ p) ∧ (fun i=>f (p i))∈_) ↔ _
  simp [event,convex_independence_preserved f hf,Set.mem_pi,hf.mem_set_image]

lemma euclid_event_measurable (n:ℕ) : MeasurableSet (event (V:=Plan) n) := by
  let C:=cartCoords
  let f (p:Fin n→Plan) (i:Fin n) := C (p i)
  have he:event n=f ⁻¹' (event (V:=Cart) n) := by
    ext p; exact (convex_independence_preserved C.toLinearMap.toAffineMap C.injective p).symm
  rw [he]; exact (Measurable.of_eval (fun i=>C.continuous.measurable.comp (measurable_pi_apply i))) isOpen_convexIndependent.measurableSet

def polyMass (n:ℕ) (K:PlanBody) : ℝ := trueSampleMass (event n) K
def polyScore (n:ℕ) (K:PlanBody) : ℝ := polyMass n K/(bodyVolume K)^n

lemma affImage_volume {P : AffParam} (hd:|P.1.det|=1) (K:PlanBody) :
    volume (affImage P K:Set Plan)=volume (K:Set Plan) := by
  have hne:P.1.det≠0:=by intro he; simp [he] at hd
  have H:=(affApply_preserving P hd).measure_preimage (s:=(affImage P K:Set Plan)) (affImage P K).isClosed.measurableSet.nullMeasurableSet
  change volume (affApply P ⁻¹' (affApply P '' (K:Set Plan)))=volume (affImage P K:Set Plan) at H
  simpa [(affApply_injective hne).preimage_image] using H.symm

lemma polyMass_affImage (n:ℕ) (K:PlanBody) {P:AffParam} (hd:|P.1.det|=1) : polyMass n (affImage P K)=polyMass n K := by
  have hne:P.1.det≠0:=by intro he; simp [he] at hd
  have hm:MeasurableSet (event n∩univ.pi (fun _:Fin n=>(affImage P K:Set Plan))):=
    (euclid_event_measurable n).inter (MeasurableSet.univ_pi fun _=>(affImage P K).isClosed.measurableSet)
  exact congrArg ENNReal.toReal (transfer_event_mass n (affMap P) (affApply_injective hne) (affApply_preserving P hd) (K:Set Plan) hm)

lemma chartMass (e : Plan≃ₗᵢ[ℝ]Plan) (n:ℕ) (K:PlanBody) :
    volume.real (event n ∩ univ.pi (fun _:Fin n=>(chartBody e K:Set Cart)))=polyMass n K := by
  have hm:MeasurableSet (event n∩univ.pi (fun _:Fin n=>(chartBody e K:Set Cart))):=
    isOpen_convexIndependent.measurableSet.inter (MeasurableSet.univ_pi (fun _=>(chartBody e K).isClosed.measurableSet))
  exact congrArg ENNReal.toReal (transfer_event_mass n (coords e).toLinearMap.toAffineMap (coords e).injective (coords_preserving e) (K:Set Plan) hm)

lemma prob_finite (n:ℕ) (K:CartBody) (hk:volume (K:Set Cart)≠0) : polygonProb n (K:Set Cart)≠⊤ := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond volume (K:Set Cart)):=ProbabilityTheory.cond_isProbabilityMeasure_of_finite hk K.isCompact.measure_ne_top
  let _ : IsProbabilityMeasure (iidLaw n (K:Set Cart)):= by unfold iidLaw; infer_instance
  exact measure_ne_top _ _

/-- Real score in the Hausdorff space = exact probability under n independent
uniform draws in *any* orthonormal chart, not merely proportional. -/
theorem chart_score (n:ℕ) (e:Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) (ha:0<bodyVolume K) :
    (polygonProb n (chartBody e K:Set Cart)).toReal=polyScore n K := by
  let C:=chartBody e K
  have hne:volume (C:Set Cart)≠0:= by
    rw [chart_volume]; intro h; simp [bodyVolume,measureReal_def,h] at ha
  have he: volume.real (C:Set Cart)=bodyVolume K := congrArg ENNReal.toReal (chart_volume e K)
  rw [polygonProb,iidLaw_eq_restrict n C.isClosed.measurableSet hne C.isCompact.measure_ne_top,Measure.smul_apply,
    Measure.restrict_apply isOpen_convexIndependent.measurableSet,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv]
  change (volume.real (C:Set Cart))⁻¹^n *volume.real (event n∩univ.pi (fun _:Fin n=>(C:Set Cart))) = _
  rw [he,chartMass,polyScore,div_eq_mul_inv,inv_pow,mul_comm]

lemma prob_le_iff_mass {K L:PlanBody} (n:ℕ) (e:Plan≃ₗᵢ[ℝ]Plan) (ha:0<bodyVolume K) (hA:bodyVolume L=bodyVolume K) :
    polygonProb n (chartBody e K:Set Cart)≤polygonProb n (chartBody e L:Set Cart) ↔ polyMass n K≤polyMass n L := by
  have hp (B:PlanBody) (hb:0<bodyVolume B) : volume (chartBody e B:Set Cart)≠0:=by rw [chart_volume]; intro he; simp [bodyVolume,measureReal_def,he] at hb
  have hL:0<bodyVolume L:=by simpa only [hA] using ha
  rw [←ENNReal.toReal_le_toReal (prob_finite n _ (hp K ha)) (prob_finite n _ (hp L hL)),chart_score _ _ _ ha,chart_score _ _ _ hL,
    polyScore,polyScore,hA,div_le_div_iff_of_pos_right (pow_pos ha _)]

/-- Unchart the literal centered graph body. Area and enclosing-radius
constraints, including their sign condition, are both transported. -/
def chartSteiner (e:Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) : PlanBody := unchart e (centered (chartBody e K))

lemma chartSteiner_class {R:ℝ} (e:Plan≃ₗᵢ[ℝ]Plan) (K:PlanBody) (hK:(K:Set Plan)⊆closedBall 0 R) :
    chartSteiner e K∈compactClass R (bodyVolume K) := by
  obtain ⟨p,hp⟩:=K.nonempty
  have hr:0≤R:=(norm_nonneg _).trans (mem_closedBall_zero_iff.mp (hK hp))
  have h1: chartBody e (chartSteiner e K)=centered (chartBody e K) := chart_unchart _ _
  constructor
  · apply (chart_disk hr e _).mp; rw [h1]; exact centered_subset_disk ((chart_disk hr e K).mpr hK)
  · apply congrArg ENNReal.toReal; rw [←chart_volume e (chartSteiner e K),h1,area_centered,chart_volume]

#print axioms chart_score
#print axioms chartSteiner_class
end
end KiwiLean.S0004.Global
```

