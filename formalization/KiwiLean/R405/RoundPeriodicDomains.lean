import KiwiLean.R405.AnalyticSurfaceAtlas
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The uniformizing coordinate of the cyclic disk-cover branch
The explicit exponential is onto the whole punctured disk or the whole round
annulus. Its fibers are exactly the real period translations, for all scales.
Hence it furnishes the *actual* global chart of any open quotient with these
fibers. Integer multiples and both boundary radii are retained. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex Real AtlasCertificate
noncomputable section

theorem qPeriod_fibers {T:ℝ} (hT:T≠0) (z w:ℂ) :
    Periodic.qParam T z=Periodic.qParam T w ↔ ∃k:ℤ,z=w+k*(T:ℂ) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩:=Periodic.qParam_left_inv_mod_period hT z
    obtain ⟨j,hj⟩:=Periodic.qParam_left_inv_mod_period hT w
    rw [h] at hi
    refine ⟨j-i,?_⟩
    push_cast
    linear_combination -(hj.symm.trans hi)
  · rintro ⟨k,rfl⟩
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨k,?_⟩
    field_simp [Complex.ofReal_ne_zero.mpr hT]


theorem qPeriod_open {T:ℝ} (hT:T≠0) : IsOpenMap (Periodic.qParam T) := by
  let c:ℂ:=2*(π:ℂ)*I/T
  have hc:c≠0:=div_ne_zero two_pi_I_ne_zero (Complex.ofReal_ne_zero.mpr hT)
  have h : Periodic.qParam T = Complex.exp ∘ (c*·) := by
    funext z
    unfold Periodic.qParam
    congr 1
    dsimp [c]
    ring
  rw [h]
  exact Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ c hc).isOpenMap

def upperSource:Set ℂ:={z|0<z.im}
def stripSource (A:ℝ):Set ℂ:={z|0<z.im ∧ z.im<A}
def puncturedRound:Set ℂ:={w|w≠0 ∧ ‖w‖<1}
def annularRound (T A:ℝ):Set ℂ:={w|Real.exp (-2*π*A/T)<‖w‖ ∧ ‖w‖<1}

theorem upper_q_range {T:ℝ} (hT:0<T) :
    range (fun z:upperSource=>Periodic.qParam T z.1)=puncturedRound := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨Periodic.qParam_ne_zero (h:=T) _,Periodic.norm_qParam_lt_one hT z.2⟩
  · rintro ⟨hn,hs⟩
    exact ⟨⟨Periodic.invQParam T w,Periodic.im_invQParam_pos_of_norm_lt_one hT hs hn⟩,
      Periodic.qParam_right_inv hT.ne' hn⟩

theorem strip_q_range {T A:ℝ} (hT:0<T) :
    range (fun z:stripSource A=>Periodic.qParam T z.1)=annularRound T A := by
  have rad (z:ℂ):Real.exp (-2*π*A/T)<‖Periodic.qParam T z‖ ↔ z.im<A := by
    rw [Periodic.norm_qParam,Real.exp_lt_exp,div_lt_div_iff_of_pos_right hT,
      mul_lt_mul_left_of_neg (by linarith [Real.pi_pos] : -2*π<0)]
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(rad _).mpr z.2.2,Periodic.norm_qParam_lt_one hT z.2.1⟩
  · rintro ⟨hl,hu⟩
    have H:w≠0:=norm_pos_iff.mp ((Real.exp_pos _).trans hl)
    have hq:=Periodic.qParam_right_inv hT.ne' H
    exact ⟨⟨Periodic.invQParam T w,Periodic.im_invQParam_pos_of_norm_lt_one hT hu H,
      (rad _).mp (hq.symm ▸ hl)⟩,hq⟩

/-- Literal cylinder coordinate on the quotient surface; every value agrees
with the actual cover projection, not merely an unidentified homeomorphism
between abstract orbit types. -/
theorem period_surface_coordinate {X:Type*} [TopologicalSpace X] {U:Set ℂ}
    (hU:IsOpen U) (x₀:U) {T:ℝ} (hT:0<T) (p:U→X) (hp:IsCoveringMap p) (onto:Surjective p)
    (fib:∀u v,p u=p v ↔ ∃k:ℤ,u.1=v.1+k*(T:ℂ)) :
    ∃C:OpenPartialHomeomorph X ℂ,C.source=univ ∧
      C.target=range (fun z:U=>Periodic.qParam T z.1) ∧ ∀z:U,C (p z)=Periodic.qParam T z.1 := by
  obtain ⟨e,_,hsource,read⟩:=range_chart_with_coordinates p (fun z:U=>Periodic.qParam T z.1)
    hp.continuous hp.isOpenMap ((Periodic.continuous_qParam (h:=T)).comp continuous_subtype_val)
    ((qPeriod_open hT.ne').comp hU.isOpenEmbedding_subtypeVal.isOpenMap)
    (fun u v=>(fib u v).trans (qPeriod_fibers hT.ne' u.1 v.1).symm) x₀
  have src:e.source=univ:=hsource.trans onto.range_eq
  refine ⟨e,src,?_,read⟩
  ext w
  constructor
  · intro hw
    obtain ⟨z,hz⟩:=onto (e.symm w)
    exact ⟨z,(read z).symm.trans (hz ▸ e.right_inv hw)⟩
  · rintro ⟨z,rfl⟩
    change Periodic.qParam T (z:ℂ)∈e.target
    rw [←read z]
    exact e.map_source (src ▸ mem_univ _)

#print axioms qPeriod_fibers
#print axioms upper_q_range
#print axioms strip_q_range
#print axioms period_surface_coordinate
end
end KiwiLean.R405