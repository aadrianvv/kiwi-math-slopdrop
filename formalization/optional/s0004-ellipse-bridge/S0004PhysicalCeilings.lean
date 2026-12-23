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
