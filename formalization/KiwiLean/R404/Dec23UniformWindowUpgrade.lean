import KiwiLean.R404.Dec23SmallFourBudget
import KiwiLean.R404.Dec23CenteredFourBox
import KiwiLean.R404.TriangularShortcutClosedArms

/-! A single small-width four-arm window at the origin suffices for
every compact parameter budget at all translated boxes, up to 2R.
The large-scale loss is a fixed multiplicative constant, NOT an extra
power of R. The four arms are clipped individually inside their original
disjoint colored regions at first contact; no color switching is used. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open Pivotal KiwiLean.R398.Arm

theorem Pivotal.FourBox.restrict_radius {ω:Config} {x:Site} {k t:ℕ}
    (W:FourBox ω x k) (t1:1≤t) (tk:t≤k):FourBox ω x t:=by
  rcases eq_or_lt_of_le tk with eq|lt
  · rwa [eq]
  obtain ⟨A⟩:=W
  have stop (i:Fin 2 ⊕ Fin 2):∃ y,latticeDist x y=t ∧ Walk (A.region i ∩ boxAround x t) (A.source i) y:=by
    apply walk_first_hit_radius_prefix (A.walk i) ((A.starts i).trans t1)
    change ¬latticeDist x (A.target i)≤t
    rw [A.ends]
    exact not_le.mpr lt
  choose y far walk using stop
  refine ⟨⟨fun i=>A.region i ∩ boxAround x t,A.source,y,?_,?_,A.starts,far,walk⟩⟩
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  intro i u h
  exact ⟨(A.colored i h.1).1,h.2⟩

theorem Clock.boxMass_antitone {p:Icc (0:ℝ) 1} {k t:ℕ} (ht:1≤t) (h:t≤k):Clock.boxMass p k≤Clock.boxMass p t:=
  measureReal_mono (μ:=siteLaw p) (fun _ hw=>Pivotal.FourBox.restrict_radius hw ht h) (measure_ne_top _ _)

/-- Widen the small origin-only comparison to the exact uniform two-sided
physical budget required by the local mass, Fisher, positivity and GPS
suppliers. The Bernoulli parameter is unchanged when clipping k to t. -/
theorem Clock.Window.uniform {E K:ℝ} (H:Clock.Window E K) (Ep:0<E) (K1:1≤K)
    (Λ:ℝ) (Λ0:0≤Λ):∃K'≥1,UniformFourBoxWindow Λ K':=by
  obtain ⟨a,ap,_,pay⟩:=finite_radius_budget (show (0:ℝ)≤1 by norm_num) Λ0 (show (0:ℝ)<1 by norm_num) Ep
  have pay':Λ*a^(3/4:ℝ)≤E:=by simpa only [mul_one] using pay
  let C:=max 1 (4/a)
  have C1:1≤C:=le_max_left _ _
  have Cp:0<C:=zero_lt_one.trans_le C1
  have coeff:1≤C^(5/4:ℝ):=Real.one_le_rpow C1 (by norm_num)
  refine ⟨K*C^(5/4:ℝ),K1.trans (le_mul_of_one_le_right (zero_le_one.trans K1) coeff),?_⟩
  have height:∀ᶠ R:ℝ in atTop, 2≤a*R:=((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [height,eventually_gt_atTop (0:ℝ)] with R two Rp p close x k kp hkr
  let n:=⌊a*R⌋₊
  have n1:1≤n:=by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact (by norm_num:(1:ℝ)≤2).trans two
  have hi:(n:ℝ)≤a*R:=Nat.floor_le (mul_pos ap Rp).le
  have lo:a*R/2≤(n:ℝ):=by linarith only [Nat.lt_floor_add_one (a*R),two]
  have gain (t:ℕ) (tr:(t:ℝ)≤a*R):|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤E:=by
    calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(a*R)^(3/4:ℝ):=mul_le_mul close (Real.rpow_le_rpow (Nat.cast_nonneg _) tr (by norm_num)) (by positivity) (by positivity)
         _ = Λ*a^(3/4:ℝ):=by rw [Real.mul_rpow ap.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
         _ ≤ _ := pay'
  apply (Clock.four_prob_le_origin p x k).trans
  by_cases kn:k≤n
  · exact (H k kp p (gain _ ((Nat.cast_le.mpr kn).trans hi))).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (zero_le_one.trans K1) coeff) (by positivity))
  have kn':n≤k:=(lt_of_not_ge kn).le
  have np:0<(n:ℝ):=by exact_mod_cast n1
  have kpos:0<(k:ℝ):=by exact_mod_cast kp
  have ratio:(k:ℝ)≤C*(n:ℝ):=by
    have ac:4≤C*a:=(div_le_iff₀ ap).mp (le_max_right _ _)
    have s:=mul_le_mul_of_nonneg_right ac Rp.le
    have t:=mul_le_mul_of_nonneg_left lo Cp.le
    nlinarith only [hkr,s,t]
  have r:=Real.rpow_le_rpow kpos.le ratio (by norm_num : (0:ℝ)≤5/4)
  have cost:(n:ℝ)^(-(5/4:ℝ))≤C^(5/4:ℝ)*(k:ℝ)^(-(5/4:ℝ)):=by
    rw [Real.mul_rpow Cp.le np.le] at r
    rw [Real.rpow_neg np.le,Real.rpow_neg kpos.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos kpos _),inv_mul_eq_div,div_le_iff₀ (Real.rpow_pos_of_pos np _)]
    exact r
  exact (Clock.boxMass_antitone n1 kn').trans ((H n n1 p (gain _ hi)).trans ((mul_le_mul_of_nonneg_left cost (zero_le_one.trans K1)).trans_eq (by ring)))

#print axioms Pivotal.FourBox.restrict_radius
#print axioms Clock.Window.uniform
end KiwiLean.R404.Triangular
