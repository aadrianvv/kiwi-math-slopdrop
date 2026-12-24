import KiwiLean.R404.TriangularFisherWidth
import KiwiLean.R404.TriangularDyadicDecomposition
/-! Read a uniformly positive atom lower bound from the actual scalar
local limit, with both rescaled bias and rescaled population in compact sets. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology
def ScalarLLT : Prop := ∃f:ℝ→ℝ,Continuous f ∧ (∀x,0<f x) ∧
  ∀e:ℝ,0<e→∀ᶠ n:ℕ in atTop,∀p:Set.Icc (0:ℝ) 1,
    |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-f (((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ))|≤e
def LowerOnWindow (Λ u v:ℝ):Prop := ∃l:ℝ,0<l ∧ ∀ᶠ R:ℝ in atTop,
  ∀p:Set.Icc (0:ℝ) 1, |(p:ℝ)-1/2| * R^(3/4:ℝ)≤Λ → ∀n:ℕ,
    u*R^volumeExponent≤n→(n:ℝ)≤v*R^volumeExponent→l*R^(-(armExponent+volumeExponent))≤fullVolumeMass p n
private lemma upper_power {n:ℕ}{v R z:ℝ}(vp:0<v)(rp:0<R)(zp:0≤z)(cap:(n:ℝ)≤v*R^volumeExponent):
    (n:ℝ)^z ≤ v^z*R^(volumeExponent*z):=by
  calc
    _ ≤ (v*R^volumeExponent)^z:=Real.rpow_le_rpow (Nat.cast_nonneg _) cap zp
    _ = _:=by rw [Real.mul_rpow vp.le (Real.rpow_nonneg rp.le _),←Real.rpow_mul rp.le]
theorem scalar_lower_on_window (llt:ScalarLLT){Λ u v:ℝ}(lp:0<Λ)(up:0<u)(vp:0<v): LowerOnWindow Λ u v:=by
  obtain ⟨f,fc,fp,asympt⟩:=llt
  let M:=Λ*v^(36/91:ℝ)
  have Mp:0≤M:=by dsimp [M];positivity
  obtain ⟨y,_,least⟩:=isCompact_Icc.exists_isMinOn (show (Icc (-M) M).Nonempty from ⟨0,by simp [Mp]⟩) fc.continuousOn
  let w:=f y/2
  have wp:0<w:=half_pos (fp _)
  let α:ℝ:=96/91
  have va:0<v^α:=Real.rpow_pos_of_pos vp _
  obtain ⟨N,hN⟩:=eventually_atTop.mp (asympt w wp)
  refine ⟨w/v^α,div_pos wp va,?_⟩
  have growing:Tendsto (fun R:ℝ=>u*R^volumeExponent) atTop atTop:=(tendsto_rpow_atTop volumeExponent_pos).const_mul_atTop up
  filter_upwards [eventually_gt_atTop (0:ℝ),growing.eventually_ge_atTop ((max 1 N:ℕ):ℝ)] with R rp minsize p bias n lo hi
  have big:max 1 N≤n:=by exact_mod_cast minsize.trans lo
  have n0:0<n:=(show 0<(1:ℕ) by decide).trans_le ((le_max_left _ _).trans big)
  have nr:(0:ℝ)<n:=by exact_mod_cast n0
  have eq₁:volumeExponent*(36/91:ℝ)=3/4:=by norm_num [volumeExponent]
  have eq₂:volumeExponent*α=armExponent+volumeExponent:=by norm_num [volumeExponent,armExponent,α]
  have pn:=upper_power vp rp (by norm_num:0≤(36/91:ℝ)) hi
  rw [eq₁] at pn
  let x:=((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ)
  have xb:|x|≤M:=by
    dsimp [x,M];rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    calc
      _ ≤ |(p:ℝ)-1/2| * (v^(36/91:ℝ)*R^(3/4:ℝ)):=mul_le_mul_of_nonneg_left pn (abs_nonneg _)
      _ = (|(p:ℝ)-1/2| *R^(3/4:ℝ))*v^(36/91:ℝ):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right bias (Real.rpow_nonneg vp.le _)
  have minimum:f y≤f x:=least (abs_le.mp xb)
  have fromllt:= (abs_le.mp (hN n ((le_max_right _ _).trans big) p)).1
  have norm:(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))=(n:ℝ)^α*fullVolumeMass p n:=by
    rw [show (187/91:ℝ)=α+1 by norm_num [α],Real.rpow_add nr,Real.rpow_one]
    field_simp [nr.ne']
  rw [norm] at fromllt
  change -w ≤ _-f x at fromllt
  have m:w≤(n:ℝ)^α*fullVolumeMass p n:=by dsimp [w] at *;linarith
  have nq:=upper_power vp rp (show 0≤α by norm_num [α]) hi
  rw [eq₂] at nq
  have mass:0≤fullVolumeMass p n:=measureReal_nonneg
  have ordered:=m.trans (mul_le_mul_of_nonneg_right nq mass)
  have wup:w/(v^α*R^(armExponent+volumeExponent))≤fullVolumeMass p n:=(div_le_iff₀ (mul_pos va (Real.rpow_pos_of_pos rp _))).mpr (by simpa only [mul_comm (fullVolumeMass p n)] using ordered)
  rw [Real.rpow_neg rp.le,←div_eq_mul_inv,div_div]
  exact wup
#print axioms scalar_lower_on_window
end KiwiLean.R404.Triangular.Shape
