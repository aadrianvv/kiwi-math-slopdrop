import KiwiLean.R404.Dec23NolinGuardedWindows
import KiwiLean.R404.Dec23CenteredFourBox
/-! Part independent of the heavier radial Russo proof. Given its
explicit finite-rectangle estimate under four-power up to the test
scale, the real stopping variable never fails in a small δt^(3/4)
window. This module does not cite any length-product estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

/-- The native finite-Russo output used by the stopping argument,
with its actual local 4-box input exposed (not a uniform window). -/
def LocalSquareRusso (K B C:ℝ):Prop :=
  ∀(p:Icc (0:ℝ) 1)(n:ℕ),0<n →
    |(p:ℝ)-(critical:ℝ)| ≤ 1/4 →
    |(p:ℝ)-(critical:ℝ)| *(B*((n:ℝ)/2)^(3/4:ℝ)) ≤ 1 →
    (∀q:Icc (0:ℝ) 1,(q:ℝ)∈Ioo (min (critical:ℝ) (minority p:ℝ)) (max (critical:ℝ) (minority p:ℝ)) →
      ∀x:Site,∀k:ℕ,1≤k → k≤n → (siteLaw q).real {ω|FourBox ω x k} ≤ K*(k:ℝ)^(-(5/4:ℝ))) →
    |(siteLaw (minority p)).real (horizontalRect 0 0 n n)-
     (siteLaw critical).real (horizontalRect 0 0 n n)| ≤
      |(p:ℝ)-(critical:ℝ)| *C*((n:ℝ)+1)^(3/4:ℝ)

theorem no_early_square_of_guarded_four {ε K B C:ℝ} (eps:ε<1/2)(_B0:0≤B)(Cp:0<C)
    (control:LocalSquareRusso K B C)
    (four:∀k:ℕ,1≤k → ∀q:Icc (0:ℝ) 1,NoEarlier ε q k → ∀x:Site,
      (siteLaw q).real {ω|FourBox ω x k}≤K*(k:ℝ)^(-(5/4:ℝ))):
    ∃b:ℝ,0<b ∧ ∀(p:Icc (0:ℝ) 1)(t:ℕ),
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1) := by
  let Z:=max 1 B
  have Zp:0<Z:=zero_lt_one.trans_le (le_max_left _ _)
  let e:=min (1/4:ℝ) (1/Z)
  have ep:0<e:=lt_min (by norm_num) (one_div_pos.mpr Zp)
  apply first_square_protects_window eps ep (mul_pos Cp (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (3/4:ℝ)))
  intro p n np first small
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have d0:0≤δ:=abs_nonneg _
  have n0:0≤(n:ℝ):=Nat.cast_nonneg _
  have n1:(1:ℝ)≤n:=by exact_mod_cast np
  have nPow:1≤(n:ℝ)^(3/4:ℝ):=Real.one_le_rpow n1 (by norm_num)
  have range:δ≤1/4:=(le_mul_of_one_le_right d0 nPow).trans (small.trans (min_le_left _ _))
  have raw:δ*(n:ℝ)^(3/4:ℝ)*Z≤1:=(le_div_iff₀ Zp).mp (small.trans (min_le_right _ _))
  have budget:δ*(B*((n:ℝ)/2)^(3/4:ℝ)) ≤ 1 := by
    have rr:((n:ℝ)/2)^(3/4:ℝ)≤(n:ℝ)^(3/4:ℝ):=Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have prod:=mul_le_mul (le_max_right 1 B) rr (Real.rpow_nonneg (by positivity) _) Zp.le
    calc _ ≤ δ*(Z*(n:ℝ)^(3/4:ℝ)):=mul_le_mul_of_nonneg_left prod d0
         _ = _ := by ring
         _ ≤ 1 := raw
  apply (control p n np range budget ?_).trans
  · have grow:((n:ℝ)+1)^(3/4:ℝ) ≤ 2^(3/4:ℝ)*(n:ℝ)^(3/4:ℝ) := by
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) n0]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left grow (mul_nonneg d0 Cp.le)).trans_eq (by ring)
  intro q hq x k kp kn
  have minorNear:(minority p:ℝ) ≤ (critical:ℝ):=by
    rw [minority_formula];change 1/2-|(p:ℝ)-1/2|≤1/2;linarith only [abs_nonneg ((p:ℝ)-1/2)]
  rw [min_eq_right minorNear,max_eq_left minorNear] at hq
  have close:|(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| := by
    rw [←minor_dist p,abs_of_nonpos (sub_nonpos.mpr hq.2.le),abs_of_nonpos (sub_nonpos.mpr minorNear)]
    linarith only [hq.1]
  exact four k kp q (first.shrink close kn) x

theorem protected_four_six_of_russo {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B)(powers:DiskPowers D B C₄ C₆ β)
    {ε G:ℝ}(eps:ε<1/2)(words:BelowLengthWords ε G)
    (calculus:∀K:ℝ,1≤K → ∃M C:ℝ,0≤M ∧ 0<C ∧ LocalSquareRusso K M C):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
      ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
        |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β) := by
  obtain ⟨⟨U,U1,four⟩,⟨V,V0,six⟩⟩:=arms_before_first_bad disks powers words
  obtain ⟨M,C,M0,Cp,control⟩:=calculus U U1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp control
    four
  have safeAt (p:Icc (0:ℝ) 1)(t:ℕ)(small:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b):
      NoEarlier ε p t := (good p t small).shrink le_rfl (Nat.le_succ _)
  exact ⟨b,bp,⟨U,U1,fun k kp p small=>four k kp p (safeAt p k small) 0⟩,
    V,V0,fun z s t sp st p small=>six z s t sp st p (safeAt p t small)⟩

#print axioms no_early_square_of_guarded_four
#print axioms protected_four_six_of_russo
end KiwiLean.R404.Triangular.Nolin
