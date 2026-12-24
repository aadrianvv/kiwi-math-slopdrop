import KiwiLean.R404.Dec24PlanarBoundaryAngle
import KiwiLean.R404.Dec24EmbeddedHardGuard
/-! All coordinate extrema of an embedded parameter square lie on the
boundary. Consequently, the vertical-slab part of the one-sided crossing
guard is a condition on the **four boundary arcs**, not on the interior
parametrization. This step does not use a planar extension theorem. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Topology GPSQuad
def frame : Set StdSquare := {z | (z.1:ℝ)=0 ∨ (z.1:ℝ)=1 ∨ (z.2:ℝ)=0 ∨ (z.2:ℝ)=1}

private theorem disc_interior {z : StdSquare} (inside : z∉frame) :
    ∃ (e : C(UnitDisk,StdSquare)), Function.Injective e ∧ e discZero = z := by
  have int : 0 < (z.1:ℝ) ∧ (z.1:ℝ)<1 ∧ 0 < (z.2:ℝ) ∧ (z.2:ℝ)<1 := by
    change ¬(_ = 0 ∨ _ = 1 ∨ _ = 0 ∨ _ = 1) at inside
    simp only [not_or] at inside
    exact ⟨lt_of_le_of_ne z.1.2.1 (fun e=>inside.1 e.symm),lt_of_le_of_ne z.1.2.2 inside.2.1,
      lt_of_le_of_ne z.2.2.1 (fun e=>inside.2.2.1 e.symm),lt_of_le_of_ne z.2.2.2 inside.2.2.2⟩
  let δ := min (min (z.1:ℝ) (1-(z.1:ℝ))) (min (z.2:ℝ) (1-(z.2:ℝ)))
  have pos : 0 < δ := lt_min (lt_min int.1 (sub_pos.mpr int.2.1)) (lt_min int.2.2.1 (sub_pos.mpr int.2.2.2))
  have side (a b : ℝ) (bnd : |b|≤1) (lo : δ≤a) (hi : δ≤1-a) : a+δ*b∈Icc (0:ℝ) 1 := by
    have low := mul_le_mul_of_nonneg_left (abs_le.mp bnd).1 pos.le
    have upp := mul_le_mul_of_nonneg_left (abs_le.mp bnd).2 pos.le
    constructor <;> linarith
  let e (w:UnitDisk) : StdSquare := (⟨(z.1:ℝ)+δ*w.val.re,side _ _ ((Complex.abs_re_le_norm _).trans w.2)
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))⟩,
    ⟨(z.2:ℝ)+δ*w.val.im,side _ _ ((Complex.abs_im_le_norm _).trans w.2)
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))⟩)
  have hc : Continuous e := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  refine ⟨⟨e,hc⟩,?_,?_⟩
  · intro a b eq
    have re := congrArg (fun w : StdSquare => (w.1:ℝ)) eq
    have im := congrArg (fun w : StdSquare => (w.2:ℝ)) eq
    exact Subtype.ext (Complex.ext (mul_left_cancel₀ pos.ne' (add_left_cancel (show (z.1:ℝ)+δ*a.val.re=(z.1:ℝ)+δ*b.val.re from re)))
      (mul_left_cancel₀ pos.ne' (add_left_cancel (show (z.2:ℝ)+δ*a.val.im=(z.2:ℝ)+δ*b.val.im from im))))
  · apply Prod.ext <;> apply Subtype.ext <;> simp [e,discZero]

theorem max_only_on_frame (f : C(StdSquare,ℂ)) (inj : Function.Injective f) {p:StdSquare}
    (all : ∀ q, (f q).re ≤ (f p).re) : p ∈ frame := by
  by_contra h
  obtain ⟨e,one,centre⟩ := disc_interior h
  apply disc_no_max_re (f.comp e) (inj.comp one)
  intro w
  simpa only [ContinuousMap.comp_apply,centre] using all (e (discBoundary w))

theorem max_on_frame (f : C(StdSquare,ℂ)) (inj : Function.Injective f) :
    ∃ p ∈ frame, ∀ z, (f z).re ≤ (f p).re := by
  obtain ⟨p,_,maxi⟩ := isCompact_univ.exists_isMaxOn (s:=Set.univ) Set.univ_nonempty
    (Complex.continuous_re.comp f.continuous).continuousOn
  have all (q : StdSquare) : (f q).re ≤ (f p).re := isMaxOn_iff.mp maxi q (Set.mem_univ q)
  exact ⟨p,max_only_on_frame f inj all,all⟩

private def heightMap {X : Type*} [TopologicalSpace X] (q : Quad X) (F : EmbeddedTest X) : C(StdSquare,ℂ) :=
  ⟨fun z=>⟨(q.chart (F.val z)).2,(q.chart (F.val z)).1⟩,
   Complex.equivRealProdCLM.symm.continuous.comp (((q.chart.continuous.comp F.val.continuous).snd).prodMk
                                     (q.chart.continuous.comp F.val.continuous).fst)⟩

private theorem height_injective {X : Type*} [TopologicalSpace X] (q : Quad X) (F : EmbeddedTest X) :
    Function.Injective (heightMap q F) := by
  intro a b eq
  apply F.2
  apply q.chart.injective
  exact Prod.ext (congrArg Complex.im eq) (congrArg Complex.re eq)

theorem abs_re_controlled_by_frame (f:C(StdSquare,ℂ)) (inj:Function.Injective f) {r : ℝ}
    (bound : ∀ t∈frame, |(f t).re| < r) : ∀ z, |(f z).re| < r := by
  obtain ⟨a,ma,up⟩ := max_on_frame f inj
  let nf : C(StdSquare,ℂ) := ⟨fun z=>-f z,f.continuous.neg⟩
  have ni : Function.Injective nf := (neg_injective : Function.Injective (fun w:ℂ=>-w)).comp inj
  obtain ⟨b,mb,down⟩ := max_on_frame nf ni
  intro z
  apply abs_lt.mpr
  constructor
  · have H : -(f z).re ≤ -(f b).re := by simpa only [nf,ContinuousMap.coe_mk,Complex.neg_re] using down z
    have L := (abs_lt.mp (bound b mb)).1
    linarith
  · exact (up z).trans_lt (abs_lt.mp (bound a ma)).2

theorem slab_controlled_by_frame {X : Type*} [TopologicalSpace X] (q : Quad X) (F : EmbeddedTest X)
    (bound : ∀ t∈frame, |(q.chart (F.val t)).2| < q.halfWidth) :
    ∀ z : StdSquare, |(q.chart (F.val z)).2| < q.halfWidth :=
  abs_re_controlled_by_frame (heightMap q F) (height_injective q F) bound
#print axioms max_on_frame
#print axioms slab_controlled_by_frame
end KiwiLean.R404.GPSBoundary
