import KiwiLean.P5d.HaarSupport
import KiwiLean.P5d.LocalizedRepair

/-! Concrete dyadic coding of a Brownian grid. The only distributional
hypothesis here is invariance of the single-letter laws under the
normalized sum and difference transform on two independent copies. -/
namespace KiwiLean.P5d.Haar
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d m k : ℕ} {s : ℝ} {μ ν : Measure (VectorD d)}
    {B : ProbabilityMeasure (WalkPath d)}

def raw (k m : ℕ) (f : WalkPath d) : Row k (VectorD d) :=
  fun i ↦ gridWord (Nat.succ_pos m) f i.val

theorem raw_measurable (k : ℕ) (h : Measurable (gridWord (d := d) (Nat.succ_pos m))) :
    Measurable (raw (d := d) k m) :=
  measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply i.val).comp h)

theorem raw_map (hm : m+1 = 2^k)
    (h : WordIID (gridWord (d := d) (Nat.succ_pos m)) (B : Measure (WalkPath d)) (m+1))
    (hμ : (B : Measure (WalkPath d)).map (fun f ↦ gridWord (Nat.succ_pos m) f 0) = μ) :
    (B : Measure (WalkPath d)).map (raw k m) = iid k μ := by
  let e : Idx k ≃ Fin (m+1) := finCongr hm.symm
  have hi : iIndepFun (fun i : Idx k ↦ fun f : WalkPath d ↦ raw k m f i)
      (B : Measure (WalkPath d)) := h.independent.precomp e.injective
  have he (i : Idx k) : (B : Measure (WalkPath d)).map (fun f ↦ raw k m f i) = μ :=
    (h.identical (e i) 0).map_eq.trans hμ
  have hh := hi.map_fun_eq_pi_map
    (fun i ↦ ((measurable_pi_apply i).comp (raw_measurable k h.measurable)).aemeasurable)
  exact hh.trans (congrArg (fun κ : Idx k → Measure (VectorD d) ↦ Measure.pi κ) (funext he))

theorem raw_extend (hm : m+1 = 2^k) (f : WalkPath d) :
    extendWord (raw k m f) = gridWord (Nat.succ_pos m) f := by
  funext i
  by_cases hi : i < 2^k
  · simp only [extendWord,dite_eq_left hi,raw]
  · have hi' : ¬i < m+1 := by omega
    rw [extendWord,dite_eq_right hi,gridWord,segmentWord,extendWord,dite_eq_right hi']
    simp

theorem shear_measurable (s : ℝ) : Measurable (shear (d := d) s) := by
  unfold shear
  fun_prop

theorem walk_shear (x : ℕ → VectorD d) (s : ℝ) (i : ℕ) :
    walk (shear s ∘ x) i = shear s (walk x i) := by
  funext r
  simp only [walk,Finset.sum_apply,Function.comp_apply,shear,sum_add_distrib,← mul_sum]
  rw [sum_comm (s := range i) (t := univ)]

theorem shear_sub (s : ℝ) (x y : VectorD d) :
    shear s (x-y) = shear s x - shear s y := by
  funext r
  simp only [shear,Pi.sub_apply,sum_sub_distrib]
  ring

def supports (k i : ℕ) : Finset (Idx k) :=
  if hi : i < 2^k then support ⟨i,hi⟩ else ∅

theorem supports_size (k i : ℕ) : (supports k i).card ≤ k+1 := by
  unfold supports
  split
  · exact support_size _
  · simp

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def coding (hm : m+1 = 2^k)
    (hi : WordIID (gridWord (d := d) (Nat.succ_pos m)) (B : Measure (WalkPath d)) (m+1))
    (hμ : (B : Measure (WalkPath d)).map (fun f ↦ gridWord (Nat.succ_pos m) f 0) = μ)
    (hν : μ.map (shear s) = ν)
    (h₁ : MeasurePreserving mix (μ.prod μ) (μ.prod μ))
    (h₂ : MeasurePreserving mix (ν.prod ν) (ν.prod ν)) :
    GridCoding B m s (Idx k) μ ν where
  encode f := transform d k (fun i ↦ shear s (raw k m f i))
  encode_meas := (transform d k).measurable.comp (measurable_pi_iff.mpr (fun i ↦
    (shear_measurable s).comp ((measurable_pi_apply i).comp (raw_measurable k hi.measurable))))
  encode_map := by
    let T (v : Row k (VectorD d)) : Row k (VectorD d) := fun i ↦ shear s (v i)
    have ht : MeasurePreserving T (iid k μ) (iid k ν) :=
      measurePreserving_pi (fun _ : Idx k ↦ μ) (fun _ ↦ ν)
        (f := fun _ ↦ shear s) (fun _ ↦ ⟨shear_measurable s,hν⟩)
    have hr : MeasurePreserving (raw k m) (B : Measure (WalkPath d)) (iid k μ) :=
      ⟨raw_measurable k hi.measurable,raw_map hm hi hμ⟩
    exact ((transform_preserving k h₂).comp (ht.comp hr)).map_eq
  decode w := extendWord (synth w)
  decode_meas := (extendWord_measurable (2^k)).comp (transform d k).symm.measurable
  decode_map := by
    change (iid k μ).map (extendWord ∘ (transform d k).symm) = _
    rw [← Measure.map_map (extendWord_measurable _) (transform d k).symm.measurable,
      (transform_preserving k h₁).symm.map_eq,← raw_map hm hi hμ,
      Measure.map_map (extendWord_measurable _) (raw_measurable k hi.measurable)]
    exact congrArg (Measure.map · (B : Measure (WalkPath d))) (funext (raw_extend hm))
  support := supports k
  locality := by
    intro i hi z w hz
    have hi' : i < 2^k := by omega
    rw [supports,dite_eq_left hi'] at hz
    exact (partial_local ⟨i,hi'⟩ z w hz).1
  sheared := by
    intro f
    refine ⟨-shear s (f 0),fun i hi' ↦ ?_⟩
    let w := fun j ↦ shear s (raw k m f j)
    change walk (extendWord ((transform d k).symm (transform d k w))) i = _
    rw [(transform d k).symm_apply_apply]
    have he : walk (extendWord w) i =
        walk (shear s ∘ gridWord (Nat.succ_pos m) f) i := by
      unfold walk
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j < 2^k := (mem_range.mp hj).trans (hi'.trans_eq hm)
      simp only [extendWord,dite_eq_left hj',w,raw,Function.comp_apply]
    rw [he,walk_shear,grid_walk _ _ hi'.le,shear_sub]
    abel

#print axioms coding
end
end KiwiLean.P5d.Haar
