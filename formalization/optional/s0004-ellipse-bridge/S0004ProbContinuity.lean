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
