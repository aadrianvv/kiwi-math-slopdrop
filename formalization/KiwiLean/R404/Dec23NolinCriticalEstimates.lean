import KiwiLean.R404.Dec23NolinRelaxedBoundary
import KiwiLean.R404.Dec23PhysicalArmWindows

/-! Critical rhombus estimates for Nolin's actual endpoint-relaxed
words, from only DGLZ's fixed-inner P4 and two-scale P6. The same
fixed inner annulus controls both microscopic radii 0 and 1. -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

def weight {j:ℕ} (p:Icc (0:ℝ) 1) (w:MixedWord j) (s t:ℕ) : ℝ :=
  (siteLaw p).real (relaxedEvent w s t)

structure DiskPowers (D:ℝ→Set Site) (B C₄ C₆ β:ℝ) : Prop where
  beta_pos:0<β
  four:∀v:ℝ,2*padding B<v →
    PhysicalArm.weight D critical 4 (2*padding B) v*v^(5/4:ℝ)≤C₄
  six:∀u v:ℝ,1≤u → u<v →
    PhysicalArm.weight D critical 6 u v≤C₆*(u/v)^(2+β)
  six_nonneg:0≤C₆

private theorem outer_offset {k t:ℝ} (kp:0<k) (t2:2≤t) :
    t/(2*k)≤(t-1)/k := by
  apply (div_le_div_iff₀ (by positivity) kp).2
  nlinarith only [mul_le_mul_of_nonneg_right t2 kp.le]

theorem critical_four_words {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β) :
    ∃K:ℝ,1≤K ∧ ∀(w:MixedWord 4)(s t:ℕ),s≤1 → 1≤t →
      weight critical w s t*(t:ℝ)^(5/4:ℝ)≤K := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith only [k8]
  let K:=max 1 (max (C₄*(2*k)^(5/4:ℝ)) ((8*k^2)^(5/4:ℝ)))
  refine ⟨K,le_max_left _ _,?_⟩
  intro w s t s1 t1
  have tp:0<(t:ℝ):=by exact_mod_cast t1
  have sub:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub t1,Nat.cast_one]
  by_cases large:8*k^2≤(t:ℝ)
  · have ksq:1≤k^2:=by nlinarith only [sq_nonneg (k-1),k8]
    have t2:2≤(t:ℝ):=by nlinarith only [large,ksq]
    have wid:2*(padding B)^2*((2:ℕ):ℝ)≤((t-1:ℕ):ℝ) := by
      rw [sub];change 2*k^2*2 ≤ (t:ℝ)-1;nlinarith only [large,ksq]
    have safe:=safe_band disks.error_nonneg (by norm_num : (1:ℝ)≤((2:ℕ):ℝ)) wid
    have sep:2*k<((t-1:ℕ):ℝ)/k := by simpa only [k,Nat.cast_ofNat,mul_comm (padding B) 2] using safe.ordered
    let P:=PhysicalArm.weight D critical 4 (2*k) (((t-1:ℕ):ℝ)/k)
    have cmp:weight critical w s t≤P := by
      simpa only [P,PhysicalArm.weight,weight,k,Nat.cast_ofNat,mul_comm (padding B) 2] using
        (measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w (by omega : s+1≤2) wid) (measure_ne_top _ _))
    have R:=powers.four _ sep
    have O: (t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k := by rw [sub];exact outer_offset kp t2
    have bd:P*((t:ℝ)/(2*k))^(5/4:ℝ)≤C₄ :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) O (by norm_num))
        (show 0≤P from measureReal_nonneg)).trans R
    exact (four_cost (by positivity : 0<2*k) tp bd cmp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h:weight critical w s t≤1:=measureReal_le_one
    exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) h).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge large).le (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem critical_six_words {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β) :
    ∃K:ℝ,0≤K ∧ ∀(w:MixedWord 6)(s t:ℕ),1≤s → s<t →
      weight critical w s t≤K*((s:ℝ)/(t:ℝ))^(2+β) := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith only [k8]
  have k1:1≤2*k:=by linarith only [k8]
  have ex:0≤2+β:=by linarith only [powers.beta_pos]
  refine ⟨max 1 C₆*(2*(2*k)^2)^(2+β),by positivity,?_⟩
  intro w s t s1 st
  have sp:0<(s:ℝ):=by exact_mod_cast s1
  have tp:0<(t:ℝ):=by exact_mod_cast sp.trans_le (by exact_mod_cast st.le : (s:ℝ)≤(t:ℝ))
  have sub:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤t),Nat.cast_one]
  have plus:((s+1:ℕ):ℝ)=(s:ℝ)+1:=by push_cast;rfl
  apply six_cost k1 ex sp tp measureReal_le_one
  intro large
  have ss:(1:ℝ)≤s:=by exact_mod_cast s1
  have t2:(2:ℝ)≤t:=by exact_mod_cast (show 2≤t by omega)
  have ksq:1≤k^2:=by nlinarith only [sq_nonneg (k-1),k8]
  have wid:2*(padding B)^2*((s+1:ℕ):ℝ)≤((t-1:ℕ):ℝ) := by
    rw [sub,plus];change 2*k^2*((s:ℝ)+1)≤(t:ℝ)-1
    nlinarith only [large,ksq,mul_le_mul_of_nonneg_left ss (sq_nonneg k)]
  have safe:=safe_band disks.error_nonneg (by rw [plus];linarith only [ss]) wid
  have R:=powers.six _ _ safe.enter safe.ordered
  have cmp:=measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w le_rfl wid) (measure_ne_top _ _)
  have nd:k*((s+1:ℕ):ℝ)≤(2*k)*(s:ℝ):=by rw [plus];nlinarith only [mul_le_mul_of_nonneg_left ss kp.le]
  have od:(t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k:=by rw [sub];exact outer_offset kp t2
  have rr:(k*((s+1:ℕ):ℝ))/(((t-1:ℕ):ℝ)/k) ≤ ((2*k)*(s:ℝ))/((t:ℝ)/(2*k)) :=
    div_le_div₀ (by positivity) nd (by positivity) od
  exact cmp.trans (R.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) rr ex) powers.six_nonneg))

#print axioms critical_four_words
#print axioms critical_six_words
end KiwiLean.R404.Triangular.Nolin
