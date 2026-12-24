import KiwiLean.R404.Dec23LandedBulkSum
import KiwiLean.R404.Dec23NolinOneScalePhysical
import KiwiLean.R404.TriangularRectRusso
import Mathlib.Analysis.Complex.ExponentialBounds
/-! In a still-nontrivial annular regime, an estimate on four actual
opposite-side landed arms in the central half of a square forces a
small EASY rectangle on the physical length scale. This does not take
a characteristic length, upper/lower Kesten product, or an easy-to-hard
comparison as input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Relation Function MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology BigOperators

/-- This lower input on actual landed paths (not pivotal counts)
is required only while there is no small easy crossing. -/
def LandedInGood (a:ℝ)(m₀:ℕ):Prop :=
  ∀(m:ℕ),0<m → m₀≤m → ∀q:Icc (0:ℝ) 1,q<critical →
    (∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross q j) →
    ∀i:Fin m×Fin m,a*(m:ℝ)^(-(5/4:ℝ)) ≤ (siteLaw q).real (landed (4*m) (island m i).val)

theorem good_guard_gives_russo_budget {a:ℝ}{m₀:ℕ} (H:LandedInGood a m₀)
    {m:ℕ}(mp:0<m)(mk:m₀≤m){q:Icc (0:ℝ) 1}(qc:q<critical)
    (good:∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross q j) :
    ((critical:ℝ)-(q:ℝ))* (a*(m:ℝ)^(3/4:ℝ)) ≤ 1 := by
  let : Fintype (axisRectangle 0 0 (4*m) (4*m)) := (axisRectangle_finite 0 0 (4*m) (4*m)).fintype
  obtain ⟨r,⟨qr,rc⟩,eq⟩:=rectRusso_ordered (4*m) (4*m) q critical qc
  have goodr : ∀j:ℕ,0<j → j≤4*m → 1/1000 < easyCross r j := by
    intro j jp jm
    have le:easyCross q j≤easyCross r j := siteLaw_real_mono_of_increasing (show q≤r from qr.le)
      ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
      (upper_increasing (upper_horizontalRect 0 0 j (2*j)))
    exact (good j jp jm).trans_le le
  have low := landed_sum_lower r mp (H m mp mk r rc goodr)
  have cq:0≤(critical:ℝ)-(q:ℝ):=sub_nonneg.mpr (le_of_lt (show (q:ℝ)<(critical:ℝ) from qc))
  have lhs := mul_le_mul_of_nonneg_left low cq
  change _ ≤ ((critical:ℝ)-(q:ℝ)) * ∑ i:axisRectangle 0 0 (4*m) (4*m),rectPivotalProbability r (4*m) (4*m) i.val at lhs
  rw [←eq] at lhs
  exact lhs.trans ((sub_le_self _ measureReal_nonneg).trans measureReal_le_one)

/-- The integer side chosen by the differential lower bound, including
the arbitrary cutoff m₀. All four-arm guards were checked at original
site configurations, not at an abstract profile. -/
theorem one_easy_scale_of_landed {a:ℝ}(ap:0<a){m₀:ℕ} (H:LandedInGood a m₀):NearEasySeed := by
  let A:ℝ:=(2/a)^(4/3:ℝ)
  have a2:0<(2:ℝ)/a:=by positivity
  have Ap:0<A:=Real.rpow_pos_of_pos a2 _
  let K:=4*(A+(m₀:ℝ)+2)+1
  have Kp:0<K:=by dsimp[K];positivity
  refine ⟨1,K,by norm_num,Kp,?_⟩
  intro p pc _near
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun he=>pc (Subtype.ext he)))
  have gap:(critical:ℝ)-(minority p:ℝ)=δ := by
    rw [minority_formula];change 1/2-(1/2-δ)=δ;ring
  have mc:minority p<critical:=show (minority p:ℝ)<(critical:ℝ) from by linarith only [gap,dp]
  let r:=referenceRadius p
  have rp:1≤r:=referenceRadius_ge_one p (fun e=>pc (Subtype.ext e))
  have rp0:0<r:=zero_lt_one.trans_le rp
  let m:=⌈A*r⌉₊+m₀+1
  have mp:0<m:=by dsimp[m];omega
  have m0:m₀≤m:=by dsimp[m];omega
  have floor:A*r ≤ (m:ℝ) := by
    have t:=Nat.le_ceil (A*r)
    dsimp[m];push_cast;linarith only [t,Nat.cast_nonneg (α:=ℝ) m₀]
  have ceil:(m:ℝ)≤A*r+m₀+2:=by
    have t:=Nat.ceil_lt_add_one (mul_pos Ap rp0).le
    dsimp[m];push_cast;linarith only [t]
  have rhalf:r^(3/4:ℝ)=δ⁻¹:=by
    change (δ^(-(4/3:ℝ)))^(3/4:ℝ)=δ⁻¹
    rw [←Real.rpow_mul dp.le];norm_num;rw [Real.rpow_neg dp.le,Real.rpow_one]
  have Ahalf:A^(3/4:ℝ)=2/a:=by
    dsimp[A];rw [←Real.rpow_mul a2.le];norm_num
  have enough:2 ≤ δ*(a*(m:ℝ)^(3/4:ℝ)) := by
    have cut:=Real.rpow_le_rpow (mul_pos Ap rp0).le floor (by norm_num : (0:ℝ)≤3/4)
    rw [Real.mul_rpow Ap.le rp0.le,Ahalf,rhalf] at cut
    calc 2 = δ * (a * ((2 / a) * δ⁻¹)) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cut ap.le) dp.le
  have small : ∃n:ℕ,0<n ∧ n≤4*m ∧ easyCross (minority p) n≤1/1000 := by
    by_contra! no
    have budget:=good_guard_gives_russo_budget H mp m0 mc no
    rw [gap] at budget
    linarith only [enough,budget]
  obtain ⟨n,np,nm,ns⟩:=small
  have nm':(n:ℝ)≤4*(m:ℝ):=by exact_mod_cast nm
  have ub:(m:ℝ)≤(A+m₀+2)*r:=by
    have t:((m₀:ℝ)+2)≤((m₀:ℝ)+2)*r:=le_mul_of_one_le_right (by positivity) rp
    nlinarith only [ceil,t]
  have c81:81*(1/1000:ℝ)≤exp (-1):=by
    rw [exp_neg,←one_div];apply (le_div_iff₀ (exp_pos 1)).mpr;linarith only [Real.exp_one_lt_three]
  exact ⟨n,np,by dsimp[K];nlinarith only [nm',ub,rp],
    (mul_le_mul_of_nonneg_left ns (by norm_num : (0:ℝ)≤81)).trans c81⟩

theorem outside_decay_from_landed_bulk {a:ℝ}(ap:0<a){m₀:ℕ}(H:LandedInGood a m₀):OffCriticalCrossingDecay :=
  outside_decay_from_one_measured_scale (one_easy_scale_of_landed ap H)

#print axioms good_guard_gives_russo_budget
#print axioms one_easy_scale_of_landed
#print axioms outside_decay_from_landed_bulk
end KiwiLean.R404.Triangular.Nolin