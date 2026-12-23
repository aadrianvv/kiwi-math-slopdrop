# S0004: conditional physical fibres – unchecked source continuation

Read the [source index](SOURCE-DRAFT.md) and [precise handoff](../../S0004-ELLIPSE-AF-BRIDGE-DRAFT.md). This is Kiwi-only draft source; no new strict-success or badge claim.

## `optional/s0004-ellipse-bridge/S0004PhysicalCeilings.lean`

```lean
import S0004FibreData
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.LinearCombination
import KiwiLean.S0004.ClusterAveraging
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Geometry and integration of actual endpoint deviations. `H` and `J` are the
two concave graph functions such that the vertical body chord is `[-J,H]`.
The ordinary weighted Prékopa theorem acts on the two physical endpoint
coordinates, not on independent upper- and lower-chain endpoint samples. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped Pointwise BigOperators
noncomputable section

variable {m : ℕ}

def chordLine (a b l r q : ℝ) : ℝ := ((b-q)*l+(q-a)*r)/(b-a)
def halfWidth (H J : ℝ→ℝ) (q:ℝ) : ℝ := (H q+J q)/2
def midChord (H J : ℝ→ℝ) (q:ℝ) : ℝ := (H q-J q)/2

def physicalUpper (H J : ℝ → ℝ) (a b t : ℝ) (v : EndpointPlane) (q : ℝ) : ℝ :=
  halfWidth H J q + t*(midChord H J q-chordLine a b (midChord H J a) (midChord H J b) q)
    - chordLine a b (v 0) (v 1) q

def upperKnots (x : ℕ→ℝ) (H J : ℝ→ℝ) (t:ℝ) (v : EndpointPlane) (i : Fin m) : ℝ :=
  physicalUpper H J (x 0) (x (m+1)) t v (x (i.val+1))

def lowerKnots (x : ℕ→ℝ) (H J : ℝ→ℝ) (t:ℝ) (v : EndpointPlane) : Fin m→ℝ :=
  upperKnots x H J (-t) (-v)

def endpointRadii (a b : ℝ) (H J : ℝ→ℝ) : EndpointPlane := Fin.cons (halfWidth H J a) (fun _ => halfWidth H J b)

def endpointRect (r : EndpointPlane) : Set EndpointPlane := {v | ∀i, -r i<v i ∧ v i<r i}

lemma endpointRect_measurable (r : EndpointPlane) : MeasurableSet (endpointRect r) := by
  have H : endpointRect r = ⋂ i, (fun v : EndpointPlane => v i) ⁻¹' Ioo (-r i) (r i) := by ext v; simp [endpointRect]
  rw [H]; exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Ioo)

lemma endpointRect_neg (r : EndpointPlane) (v : EndpointPlane) : -v∈endpointRect r ↔ v∈endpointRect r := by
  constructor <;> intro H i <;> obtain ⟨hl,hr⟩ := H i <;> simp only [Pi.neg_apply] at * <;> constructor <;> linarith

lemma endpointRect_convex (r : EndpointPlane) : Convex ℝ (endpointRect r) := by
  intro u hu v hv c e hc he hce i
  have H1 := hu i; have H2 := hv i
  change -r i < c*u i + e*v i ∧ c*u i + e*v i < r i
  by_cases h : 0<c
  · constructor
    · nlinarith only [mul_lt_mul_of_pos_left H1.1 h,mul_le_mul_of_nonneg_left H2.1.le he,congrArg (fun z => z*r i) hce]
    · nlinarith only [mul_lt_mul_of_pos_left H1.2 h,mul_le_mul_of_nonneg_left H2.2.le he,congrArg (fun z => z*r i) hce]
  · have hc0 : c=0 := le_antisymm (le_of_not_gt h) hc
    have he1 : e=1 := by linarith
    simpa [hc0,he1] using H2

lemma endpointRect_ne_top (r : EndpointPlane) : volume (endpointRect r) ≠ ⊤ :=
  ((measure_mono (show endpointRect r ⊆ Icc (-r) r from fun _ h => ⟨fun i => (h i).1.le,fun i => (h i).2.le⟩)).trans_lt isCompact_Icc.measure_lt_top).ne

lemma chordLine_endpoints {a b : ℝ} (hab : a<b) (l r : ℝ) :
    chordLine a b l r a = l ∧ chordLine a b l r b = r := by
  have h : b-a≠0 := (sub_pos.mpr hab).ne'
  unfold chordLine; constructor <;> field_simp <;> ring

lemma physicalUpper_blend (H J : ℝ→ℝ) (a b t u c e q :ℝ) (v w : EndpointPlane) (hce : c+e=1) :
    physicalUpper H J a b (c*t+e*u) (c • v+e • w) q = c*physicalUpper H J a b t v q + e*physicalUpper H J a b u w q := by
  simp only [physicalUpper,chordLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -(halfWidth H J q)*hce

lemma physicalUpper_concave {H J : ℝ→ℝ} {a b t :ℝ} (hH : ConcaveOn ℝ (Icc a b) H) (hJ : ConcaveOn ℝ (Icc a b) J)
    (ht : t∈Icc (-1:ℝ) 1) (v : EndpointPlane) : ConcaveOn ℝ (Icc a b) (physicalUpper H J a b t v) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy c e hc he hce
  have HS := hH.2 hx hy hc he hce
  have JS := hJ.2 hx hy hc he hce
  simp only [smul_eq_mul] at HS JS ⊢
  have h1 : 0≤(1+t)/2 := by linarith [ht.1]
  have h2 : 0≤(1-t)/2 := by linarith [ht.2]
  have elim (l r : ℝ) : chordLine a b l r (c*x+e*y) = c*chordLine a b l r x+e*chordLine a b l r y := by
    unfold chordLine; linear_combination -((b*l-a*r)/(b-a))*hce
  simp only [physicalUpper,elim,halfWidth,midChord]
  nlinarith only [mul_le_mul_of_nonneg_left HS h1,mul_le_mul_of_nonneg_left JS h2]

lemma concave_secant_numerator {D : Set ℝ} {f : ℝ→ℝ} (hf : ConcaveOn ℝ D f) {l q r : ℝ}
    (hl : l∈D) (hr : r∈D) (hlq : l<q) (hqr : q<r) : (r-q)*f l+(q-l)*f r ≤ (r-l)*f q := by
  have hp := sub_pos.mpr (hlq.trans hqr)
  have ha : 0≤(r-q)/(r-l) := div_nonneg (sub_pos.mpr hqr).le hp.le
  have hb : 0≤(q-l)/(r-l) := div_nonneg (sub_pos.mpr hlq).le hp.le
  have he : (r-q)/(r-l)+(q-l)/(r-l)=1 := by field_simp; ring
  have hx : (r-q)/(r-l)*l+(q-l)/(r-l)*r=q := by field_simp; ring
  have H := hf.2 hl hr ha hb he
  simp only [smul_eq_mul,hx] at H
  have eq (z w : ℝ) : z/(r-l)*w = (z*w)/(r-l) := by ring
  simp_rw [eq,←add_div] at H
  exact ((div_le_iff₀ hp).mp H).trans_eq (mul_comm _ _)

/-- Lowering the two endpoint ceilings to zero preserves local chain concavity.
This handles both extreme inequalities, not just triples of interior sites. -/
lemma sample_concave_reset (x : ℕ→ℝ) (hx : StrictMono x) (f : ℝ→ℝ)
    (hf : ConcaveOn ℝ (Icc (x 0) (x (m+1))) f) (h0 : 0≤f (x 0)) (hl : 0≤f (x (m+1))) :
    ConcaveChain x (fun i : Fin m => f (x (i.val+1))) := by
  intro i
  have hm (j : ℕ) (hj : j≤m+1) : x j∈Icc (x 0) (x (m+1)) := ⟨hx.monotone (Nat.zero_le _),hx.monotone hj⟩
  have hL : x i.val < x (i.val+1) := hx (by omega)
  have hR : x (i.val+1) < x (i.val+2) := hx (by omega)
  have hP : prevHeight (fun j : Fin m => f (x (j.val+1))) i ≤ f (x i.val) := by
    unfold prevHeight; split
    · rename_i h; simp [show i.val-1+1=i.val by omega]
    · rename_i h; simpa [show i.val=0 by omega] using h0
  have hN : nextHeight (fun j : Fin m => f (x (j.val+1))) i ≤ f (x (i.val+2)) := by
    unfold nextHeight; split
    · rfl
    · rename_i h; simpa [show i.val+2=m+1 by omega] using hl
  exact (add_le_add (mul_le_mul_of_nonneg_left hP (sub_pos.mpr hR).le) (mul_le_mul_of_nonneg_left hN (sub_pos.mpr hL).le)).trans
    (concave_secant_numerator hf (hm _ (by omega)) (hm _ (by omega)) hL hR)

/-- Interior endpoint draws give actual positive clearance at *every* interior
abscissa even for linear (not strictly concave) side profiles. -/
lemma physical_knots (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J)
    {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) {v : EndpointPlane} (hv : v∈endpointRect (endpointRadii (x 0) (x (m+1)) H J)) :
    (∀ i : Fin m, 0<upperKnots x H J t v i) ∧ ConcaveChain x (upperKnots (m:=m) x H J t v) := by
  let a := x 0
  let b := x (m+1)
  have hab : a<b := hx (by omega)
  let f := physicalUpper H J a b t v
  have hf : ConcaveOn ℝ (Icc a b) f := physicalUpper_concave hH hJ ht v
  have hend0 : f a = halfWidth H J a-v 0 := by simp [f,physicalUpper,(chordLine_endpoints hab _ _).1]
  have hend1 : f b = halfWidth H J b-v 1 := by simp [f,physicalUpper,(chordLine_endpoints hab _ _).2]
  have ha : 0<f a := by rw [hend0]; exact sub_pos.mpr (hv 0).2
  have hb : 0<f b := by rw [hend1]; exact sub_pos.mpr (hv 1).2
  refine ⟨fun i => ?_,sample_concave_reset x hx f hf ha.le hb.le⟩
  have h1 : a<x (i.val+1) := hx (by omega)
  have h2 : x (i.val+1)<b := hx (by omega)
  have sec := concave_secant_numerator hf ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ h1 h2
  exact pos_of_mul_pos_right ((add_pos (mul_pos (sub_pos.mpr h2) ha) (mul_pos (sub_pos.mpr h1) hb)).trans_le sec) (sub_pos.mpr hab).le

lemma assignmentMass_comm (x : ℕ → ℝ) (U V : Fin m → ℝ) : assignmentMass x U V = assignmentMass x V U := by
  let e : Equiv.Perm (Finset (Fin m)) := compl_involutive.toPerm _
  unfold assignmentMass
  rw [← Equiv.sum_comp e (fun S => volume.real (selectedChain x V S) * volume.real (selectedChain x U Sᶜ))]
  apply Finset.sum_congr rfl
  intro S _; change _=volume.real (selectedChain x V Sᶜ) * volume.real (selectedChain x U Sᶜᶜ)
  rw [compl_compl,mul_comm]

lemma assignmentMass_mono (x : ℕ → ℝ) {U V U' V' : Fin m→ℝ} (hu : U ≤ U') (hv : V ≤ V') :
    assignmentMass x U V ≤ assignmentMass x U' V' := by
  apply Finset.sum_le_sum
  intro S _
  have H (s : Finset (Fin m)) (p q : Fin m→ℝ) (hp : p≤q) : volume.real (selectedChain x p s) ≤ volume.real (selectedChain x q s) :=
    measureReal_mono (polygonalPoly_mono _ (fun j => hp _)) (polygonalPoly_volume_ne_top _ _)
  exact mul_le_mul (H S _ _ hu) (H Sᶜ _ _ hv) measureReal_nonneg measureReal_nonneg

lemma measurable_assignmentMass {Ω : Type*} [MeasurableSpace Ω] (x : ℕ→ℝ) (U V : Ω→Fin m→ℝ)
    (hu : ∀ i, Measurable (fun ω => U ω i)) (hv : ∀ i, Measurable (fun ω => V ω i)) :
    Measurable (fun ω => assignmentMass x (U ω) (V ω)) :=
  Finset.measurable_fun_sum _ (fun _ _ => (measurable_polygonalPoly_volume _ _ (fun _ => hu _)).mul
    (measurable_polygonalPoly_volume _ _ (fun _ => hv _)))

def rectangleAssignment (m : ℕ) (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) : EndpointPlane→ℝ :=
  (endpointRect (endpointRadii (x 0) (x (m+1)) H J)).indicator
    (fun p => assignmentMass x (upperKnots (m:=m) x H J t p) (lowerKnots x H J t p))

lemma rectangleAssignment_nonneg (m : ℕ) (x : ℕ→ℝ) (H J : ℝ→ℝ) (t :ℝ) (p : EndpointPlane) :
    0≤rectangleAssignment m x H J t p := by
  unfold rectangleAssignment; apply indicator_nonneg; intro _ _; exact assignmentMass_nonneg ..

lemma rectAssignment_measurable (m : ℕ) (x : ℕ→ℝ) (H J : ℝ→ℝ) (t :ℝ) : Measurable (rectangleAssignment m x H J t) := by
  apply Measurable.indicator _ (endpointRect_measurable _)
  apply measurable_assignmentMass
  · intro i; unfold upperKnots physicalUpper chordLine; fun_prop
  · intro i; unfold lowerKnots upperKnots physicalUpper chordLine; fun_prop

lemma upper_lower_sum (x : ℕ→ℝ) (H J : ℝ→ℝ) (t :ℝ) (p : EndpointPlane) (i : Fin m) :
    upperKnots x H J t p i+lowerKnots x H J t p i=H (x (i.val+1))+J (x (i.val+1)) := by
  simp only [upperKnots,lowerKnots,physicalUpper,chordLine,halfWidth,midChord,Pi.neg_apply]
  ring

lemma physical_pair_data (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J)
    {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) {p : EndpointPlane} (hp : p∈endpointRect (endpointRadii (x 0) (x (m+1)) H J)) :
    (∀ i : Fin m,0<upperKnots x H J t p i) ∧ (∀ i : Fin m,0<lowerKnots x H J t p i) ∧
    ConcaveChain x (upperKnots (m:=m) x H J t p) ∧ ConcaveChain x (lowerKnots (m:=m) x H J t p) := by
  have A := physical_knots x hx H J hH hJ ht hp
  have B := physical_knots x hx H J hH hJ (t := -t) (show -t∈Icc (-1:ℝ) 1 from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    ((endpointRect_neg _ _).mpr hp)
  exact ⟨A.1,B.1,A.2,B.2⟩

lemma rectAssignment_integrable (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J)
    {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) : Integrable (rectangleAssignment m x H J t) := by
  let r := endpointRadii (x 0) (x (m+1)) H J
  let w (i : Fin m) := H (x (i.val+1))+J (x (i.val+1))
  let C := assignmentMass x w w
  let g (p : EndpointPlane) := assignmentMass x (upperKnots (m:=m) x H J t p) (lowerKnots x H J t p)
  have hm : Measurable g := measurable_assignmentMass x _ _ (by intro i; unfold upperKnots physicalUpper chordLine; fun_prop)
    (by intro i; unfold lowerKnots upperKnots physicalUpper chordLine; fun_prop)
  have hi : IntegrableOn (fun _ : EndpointPlane => C) (endpointRect r) := integrableOn_const (endpointRect_ne_top r)
  apply (integrable_indicator_iff (endpointRect_measurable r)).mpr
  apply hi.mono' hm.aestronglyMeasurable
  apply (ae_restrict_iff' (endpointRect_measurable r)).mpr
  apply Filter.Eventually.of_forall
  intro p hp
  obtain ⟨hU,hV,_,_⟩ := physical_pair_data x hx H J hH hJ ht hp
  rw [Real.norm_eq_abs,abs_of_nonneg (assignmentMass_nonneg ..)]
  exact assignmentMass_mono x (fun i => (le_add_of_nonneg_right (hV i).le).trans_eq (upper_lower_sum x H J t p i))
    (fun i => (le_add_of_nonneg_left (hU i).le).trans_eq (upper_lower_sum x H J t p i))

def endpointAverage (m : ℕ) (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) : ℝ := ∫ p, rectangleAssignment m x H J t p

#print axioms rectAssignment_integrable

end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004ProbContinuity.lean`

```lean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-! Lift strictness at a single ordered tuple to a positive-volume open region.
Represent the conditional heights by a fixed unit cube, not a moving box. The
result is stated for *any* Boolean predicate on oriented triple signs; in
particular it applies to the all-vertices predicate from the planar hull lane.
There is no uniform modulus for the changes of signs or distances to degeneracy. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev OrderedTriple (n : ℕ) := {u : Fin n × Fin n × Fin n // u.1<u.2.1 ∧ u.2.1<u.2.2}
variable {n : ℕ}

def middleOrientation (x y : Fin n→ℝ) (t : OrderedTriple n) : ℝ :=
  let i:=t.val.1; let j:=t.val.2.1; let k:=t.val.2.2
  (x k-x i)*y j-(x k-x j)*y i-(x j-x i)*y k

def rankHeights (x : Fin n→ℝ) (lo w : ℝ→ℝ) (u : Fin n→ℝ) (i : Fin n) : ℝ :=
  lo (x i)+u i*w (x i)

def orderSigns (x : Fin n→ℝ) (lo w : ℝ→ℝ) (u : Fin n→ℝ) (T : OrderedTriple n) : Bool :=
  if 0<middleOrientation x (rankHeights x lo w u) T then true else false

/-- The box is fixed and its measure is one, with no density factor depending
on the positions hidden in this functional. -/
def orderTypeMass (P : (OrderedTriple n→Bool)→Bool) (lo w:ℝ→ℝ) (x : Fin n→ℝ) : ℝ :=
  ∫ u in Icc (0 : Fin n→ℝ) 1, if P (orderSigns x lo w u) then (1:ℝ) else 0

private lemma level_null_of_linear_ne_zero (L : (Fin n→ℝ)→ₗ[ℝ]ℝ) (hL : L≠0) (c:ℝ) :
    volume {u | L u=c}=0 := by
  by_cases hw : ∃ w, L w = c
  · obtain ⟨w,hw⟩:=hw
    have ker : L.ker≠⊤ := fun he => hL (LinearMap.ker_eq_top.mp he)
    have inc : {u|L u=c} ⊆ (fun u=>u + -w) ⁻¹' (L.ker : Set _) := by
      intro u hu; change L (u + -w)=0; rw [map_add,map_neg,hw,show L u=c from hu,add_neg_cancel]
    apply measure_mono_null inc
    rw [measure_preimage_add_right,Measure.addHaar_submodule _ _ ker]
  · rw [show {u|L u=c}=∅ from eq_empty_iff_forall_notMem.mpr (fun z hz => hw ⟨z,hz⟩),measure_empty]

/-- For distinct abscissae and positive width the orientation is not
identically zero: varying only the middle height has slope `(x_k−x_i)w_j`. -/
lemma rankOrientation_null (x : Fin n→ℝ) (hx : StrictMono x) (lo w : ℝ→ℝ)
    (hw : ∀ i, 0<w (x i)) (T : OrderedTriple n) :
    volume {u | middleOrientation x (rankHeights x lo w u) T=0}=0 := by
  let i:=T.val.1; let j:=T.val.2.1; let k:=T.val.2.2
  have hij : i<j:=T.property.1
  have hjk : j<k:=T.property.2
  let A (p : Fin n) := (LinearMap.proj p : (Fin n→ℝ)→ₗ[ℝ]ℝ)
  let L : (Fin n→ℝ)→ₗ[ℝ]ℝ := ((x k-x i)*w (x j)) • A j - ((x k-x j)*w (x i)) • A i - ((x j-x i)*w (x k)) • A k
  let b := middleOrientation x (fun p=>lo (x p)) T
  have val (u : Fin n→ℝ) : middleOrientation x (rankHeights x lo w u) T = b + L u := by
    simp only [middleOrientation,rankHeights,b,L,A,i,j,k,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]; ring
  have hL : L≠0 := by
    intro H
    have e := congrArg (fun B : (Fin n→ℝ)→ₗ[ℝ]ℝ=>B (Pi.single j 1)) H
    have hpos := mul_pos (sub_pos.mpr (hx (hij.trans hjk))) (hw j)
    let u : Fin n→ℝ := Pi.single j 1
    have ui : u i=0 := Pi.single_eq_of_ne hij.ne 1
    have uj : u j=1 := Pi.single_eq_same j 1
    have uk : u k=0 := Pi.single_eq_of_ne hjk.ne' 1
    change ((x k-x i)*w (x j))*u j-((x k-x j)*w (x i))*u i-((x j-x i)*w (x k))*u k=0 at e
    rw [ui,uj,uk,mul_zero,mul_zero,mul_one,sub_zero,sub_zero] at e
    exact hpos.ne' e
  apply measure_mono_null _ (level_null_of_linear_ne_zero L hL (-b))
  intro u hu; change L u = -b; have H:=show middleOrientation x (rankHeights x lo w u) T=0 from hu
  rw [val] at H; linarith

lemma measurable_orderSigns (x : Fin n→ℝ) (lo w : ℝ→ℝ) : Measurable (orderSigns x lo w) := by
  apply Measurable.of_eval; intro T
  have h : Measurable (fun u => middleOrientation x (rankHeights x lo w u) T) := by
    unfold middleOrientation rankHeights; fun_prop
  unfold orderSigns
  exact measurable_const.ite (measurableSet_lt measurable_const h) measurable_const

/-- The true normalized-height conditional probability of any order-type
property varies continuously at every interior tuple of distinct abscissae. -/
theorem continuousAt_orderTypeMass (P : (OrderedTriple n→Bool)→Bool) (lo w:ℝ→ℝ) (x : Fin n→ℝ)
    (hx : StrictMono x) (hw : ∀ i,0<w (x i)) (hl : ∀i,ContinuousAt lo (x i))
    (hc : ∀i,ContinuousAt w (x i)) : ContinuousAt (orderTypeMass P lo w) x := by
  classical
  let B:=Icc (0 : Fin n→ℝ) 1
  let μ : Measure (Fin n→ℝ) := volume.restrict B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let ev (z u:Fin n→ℝ) : ℝ := if P (orderSigns z lo w u) then 1 else 0
  let φ (s : OrderedTriple n→Bool) : ℝ := if P s then 1 else 0
  have hm (z:Fin n→ℝ) : Measurable (ev z) := (measurable_of_finite φ).comp (measurable_orderSigns z lo w)
  change Tendsto (fun z=>∫ u, ev z u ∂μ) (𝓝 x) (𝓝 (∫ u, ev x u ∂μ))
  apply tendsto_integral_filter_of_norm_le_const (.of_forall fun z=>(hm z).aestronglyMeasurable)
  · refine ⟨1,.of_forall fun z=>.of_forall fun u=>?_⟩
    dsimp [ev]; split <;> norm_num
  · have H : ∀ᵐ u ∂μ, ∀ T : OrderedTriple n,middleOrientation x (rankHeights x lo w u) T ≠ 0 := by
      apply ae_restrict_of_ae
      apply ae_all_iff.mpr
      intro T
      apply ae_iff.mpr
      simpa only [not_not] using rankOrientation_null x hx lo w hw T
    filter_upwards [H] with u hu
    have Hs (T : OrderedTriple n) : ∀ᶠ z in 𝓝 x, orderSigns z lo w u T=orderSigns x lo w u T := by
      have hy (i:Fin n) : ContinuousAt (fun z:Fin n→ℝ => rankHeights z lo w u i) x :=
        ((hl i).comp (f:=fun z : Fin n→ℝ=>z i) (continuous_apply i).continuousAt).add (continuousAt_const.mul ((hc i).comp (f:=fun z : Fin n→ℝ=>z i) (continuous_apply i).continuousAt))
      have hz : ContinuousAt (fun z=>middleOrientation z (rankHeights z lo w u) T) x := by
        unfold middleOrientation; fun_prop
      rcases lt_or_gt_of_ne (hu T) with hl | hr
      · filter_upwards [hz.tendsto.eventually_lt_const hl] with z h; simp [orderSigns,not_lt.mpr h.le,not_lt.mpr hl.le]
      · filter_upwards [hz.tendsto.eventually_const_lt hr] with z h; simp [orderSigns,h,hr]
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_all.mpr Hs] with z he
    simp only [ev,show orderSigns z lo w u = orderSigns x lo w u from funext he]

/-- A strict gain between two conditioned laws is not confined to the
particular clustered tuple: it holds on a neighborhood and that neighborhood
has positive ambient Lebesgue measure. -/
theorem positive_volume_orderType_gap (P : (OrderedTriple n→Bool)→Bool) (lo₀ lo₁ w:ℝ→ℝ) (x : Fin n→ℝ)
    (hx : StrictMono x) (hw : ∀ i,0<w (x i)) (h₀ : ∀i,ContinuousAt lo₀ (x i))
    (h₁ : ∀i,ContinuousAt lo₁ (x i)) (hwc : ∀i,ContinuousAt w (x i))
    (hgap : orderTypeMass P lo₀ w x < orderTypeMass P lo₁ w x) :
    0 < volume {z : Fin n→ℝ | orderTypeMass P lo₀ w z < orderTypeMass P lo₁ w z} := by
  apply Measure.measure_pos_of_mem_nhds volume (x:=x)
  exact (continuousAt_orderTypeMass P lo₀ w x hx hw h₀ hwc).tendsto.eventually_lt
    (continuousAt_orderTypeMass P lo₁ w x hx hw h₁ hwc).tendsto hgap

#print axioms positive_volume_orderType_gap
end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004SteinerFibre.lean`

```lean
import S0004FibreComparison
import S0004EndpointMarginal
import S0004PhysicalCeilings
import S0004QuasiconcaveLimit
import Mathlib.MeasureTheory.Group.Integral

/-! Section 3: a complete conditional Steiner comparison for the *real*
rectangle integral of the *actual* selected-chain masses. Baseline deviations
are shared between both chains. Boundary points can be discarded because the
two rectangle sides have Lebesgue measure zero. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped Pointwise
noncomputable section

variable {m : ℕ}

lemma rectangleAssignment_logconcave (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (hm : 0<m)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J)
    {t u : ℝ} (ht : t∈Icc (-1:ℝ) 1) (hu : u∈Icc (-1:ℝ) 1) {c e : ℝ} (hc : 0<c) (he : 0<e) (hce : c+e=1)
    (p q : EndpointPlane) : rectangleAssignment m x H J t p ^ c * rectangleAssignment m x H J u q ^ e ≤
      rectangleAssignment m x H J (c*t+e*u) (c • p+e • q) := by
  let R := endpointRect (endpointRadii (x 0) (x (m+1)) H J)
  by_cases hp : p∈R
  · by_cases hq : q∈R
    · have hpq := endpointRect_convex _ hp hq hc.le he.le hce
      obtain ⟨pU,pV,pc,pd⟩ := physical_pair_data x hx H J hH hJ ht hp
      obtain ⟨qU,qV,qc,qd⟩ := physical_pair_data x hx H J hH hJ hu hq
      have hh := assignmentMass_logconcave x hx hm _ _ _ _ pU pV qU qV pc pd qc qd hc he hce
      have hu' : upperKnots (m:=m) x H J (c*t+e*u) (c • p+e • q)=c • upperKnots x H J t p+e • upperKnots x H J u q := by
        funext i; exact physicalUpper_blend H J _ _ _ _ _ _ _ _ _ hce
      have hl' : lowerKnots (m:=m) x H J (c*t+e*u) (c • p+e • q)=c • lowerKnots x H J t p+e • lowerKnots x H J u q := by
        funext i
        have H1 : -(c*t+e*u)=c*(-t)+e*(-u) := by ring
        have H2 : -(c • p+e • q)=c • (-p)+e • (-q) := by simp
        simp only [lowerKnots,upperKnots,H1,H2,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
        exact physicalUpper_blend H J _ _ _ _ _ _ _ _ _ hce
      simpa only [rectangleAssignment,indicator_of_mem hp,indicator_of_mem hq,indicator_of_mem hpq,hu',hl'] using hh
    · have hq0 : rectangleAssignment m x H J u q=0 := indicator_of_notMem hq _
      rw [hq0,Real.zero_rpow he.ne',mul_zero]; exact rectangleAssignment_nonneg ..
  · have hp0 : rectangleAssignment m x H J t p=0 := indicator_of_notMem hp _
    rw [hp0,Real.zero_rpow hc.ne',zero_mul]; exact rectangleAssignment_nonneg ..

/-- The superlevel is convex for the genuine integral restricted to the same
physical pair of endpoint samples at every value of the midpoint parameter. -/
theorem endpointAverage_quasiconcave (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (hm : 0<m)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J) :
    QuasiconcaveOn ℝ (Icc (-1:ℝ) 1) (endpointAverage m x H J) :=
  quasiconcave_endpoint_integral _ (convex_Icc ..) _ (fun t _ => rectAssignment_measurable ..)
    (fun t ht => rectAssignment_integrable x hx H J hH hJ ht) (fun t _ => rectangleAssignment_nonneg ..)
    (fun t ht u hu _ _ hc he hce p q => rectangleAssignment_logconcave x hx H J hm hH hJ ht hu hc he hce p q)

lemma endpointAverage_even (m : ℕ) (x : ℕ→ℝ) (H J : ℝ→ℝ) (t :ℝ) :
    endpointAverage m x H J (-t) = endpointAverage m x H J t := by
  have hh (p : EndpointPlane) : rectangleAssignment m x H J (-t) (-p)=rectangleAssignment m x H J t p := by
    by_cases h : p∈endpointRect (endpointRadii (x 0) (x (m+1)) H J)
    · have hn := (endpointRect_neg _ _).mpr h
      simp only [rectangleAssignment,indicator_of_mem hn,indicator_of_mem h,lowerKnots,neg_neg]
      exact assignmentMass_comm ..
    · have hn := fun hh => h ((endpointRect_neg _ _).mp hh)
      simp only [rectangleAssignment,indicator_of_notMem hn,indicator_of_notMem h]
  unfold endpointAverage
  rw [←integral_neg_eq_self (rectangleAssignment m x H J (-t)) volume]
  simp only [hh]

/-- Fixed physical abscissae, genuine endpoint/assignment integral, no assumed
concavity, evenness, or mixed-volume identities in the comparison. -/
theorem conditional_steiner_fibre (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (hm : 0<m)
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H) (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J)
    {t :ℝ} (ht : t∈Icc (-1:ℝ) 1) : endpointAverage m x H J t ≤ endpointAverage m x H J 0 :=
  (even_quasiconcave_bounds (endpointAverage_quasiconcave x hx H J hm hH hJ) (fun t _ => endpointAverage_even ..) ht).2

#print axioms conditional_steiner_fibre
end
end KiwiLean.S0004
```

## `optional/s0004-ellipse-bridge/S0004StrictPhysical.lean`

```lean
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
  rw [measureReal_def,endMeasure_univ,Real.volume_Icc_pi_toReal (fun i => (neg_nonpos.mpr (hr i).le).trans (hr i).le)]
  exact (Finset.prod_pos fun i _ => sub_pos.mpr ((neg_lt_zero.mpr (hr i)).trans (hr i))).ne'

lemma openClosedEndpoint_ae (r:EndpointPlane) : endpointRect r =ᵐ[volume] Icc (-r) r := by
  have h : endpointRect r = pi univ (fun i => Ioo (-r i) (r i)) := by ext v; simp [endpointRect]
  rw [h]; exact Measure.univ_pi_Ioo_ae_eq_Icc (fun _ : Fin 2 => (volume : Measure ℝ))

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
  exact (hH.continuousOn_interior h).continuousAt (isOpen_interior.mem_nhds h)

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
    rw [integral_subtype_comap measurableSet_Icc,endpointAverage,rectangleAssignment,integral_indicator (endpointRect_measurable _)]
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
  have hρ : Continuous ρ := by unfold ρ physicalShift chordLine; fun_prop
  have ul (t:ℝ) (ht:t∈I) (p:EndDomain r) : (U t).limit p = ρ p+bend H J a s b*t := by simp [U,physicalClusterCeiling,clamp_mem ht,ρ,physicalUpper_shift]
  have vl (t:ℝ) (ht:t∈I) (p:EndDomain r) : (V t).limit p = W-(ρ p+bend H J a s b*t) := by
    have ht':-t∈I:=⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hh:=physicalUpper_pair_sum H J a s b t p.val
    simp only [physicalUpper_shift] at hh
    simp only [V,physicalClusterCeiling,clamp_mem ht',physicalUpper_shift,ρ,W]
    linarith
  have H' := strict_raw_cluster_average μ has hsb (by dsimp [B,W]; linarith) hS hδ hμ ρ hρ U V ul vl qg eg
  filter_upwards [hm,H'] with e he hlt
  change g e 1<g e 0 at hlt
  rw [ident e he 1 (by constructor <;> norm_num),ident e he 0 (by constructor <;> norm_num)] at hlt
  exact hlt

#print axioms strict_physical_cluster
end
end KiwiLean.S0004
```
