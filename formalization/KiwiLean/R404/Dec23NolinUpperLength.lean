import KiwiLean.R404.Dec23NolinSingleHexLower
/-! The *upper* correlation-length inequality is a consequence of the
other half of Kesten's characteristic product and the true, ordered
critical four-arm lower, not an assumed power-law length ratio. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock

structure ProductUpper (L:Icc (0:ℝ) 1→ℕ) (u₀ A:ℝ) : Prop where
  neighborhood:0<u₀
  cost:0<A
  near:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)| ≤ u₀ →
    |(p:ℝ)-(critical:ℝ)| *(L p:ℝ)^2*weight critical alternatingFour 0 (L p) ≤ A
  far:∃N:ℕ,∀p:Icc (0:ℝ) 1,u₀ < |(p:ℝ)-(critical:ℝ)| → L p ≤ N

theorem upper_characteristic_length {T:ℝ→Set Site} {C d:ℝ} (disk:DiskInput T C d)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ A:ℝ} (raw:ProductUpper L u₀ A):
    ∃K:ℝ,0<K ∧ ∀p:Icc (0:ℝ) 1,p≠critical →
      (L p:ℝ) ≤ K*|(p:ℝ)-(critical:ℝ)|^(-(4/3:ℝ)) := by
  obtain ⟨c,cp,lo⟩:=critical_ordered_lower_of_disk disk
  obtain ⟨N,hn⟩:=eventually_atTop.mp lo
  obtain ⟨M,far⟩:=raw.far
  let k:ℝ:=max (1+N+M) ((A/c)^(4/3:ℝ))
  have kn:1+(N:ℝ)+M ≤ k:=le_max_left _ _
  have kp:0<k:=(by positivity : 0<1+(N:ℝ)+M).trans_le kn
  refine ⟨k,kp,?_⟩
  intro p pc
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have une:(p:ℝ)≠(critical:ℝ):=fun eq=>pc (Subtype.ext eq)
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr une)
  have d1:δ ≤ 1:=by
    apply abs_le.mpr
    change -1 ≤ (p:ℝ)-1/2 ∧ (p:ℝ)-1/2 ≤ 1
    constructor <;> linarith only [p.property.1,p.property.2]
  have span:1 ≤ δ^(-(4/3:ℝ)):=by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos dp d1 (by norm_num : -(4/3:ℝ) ≤ 0)
  have cheap:k ≤ k*δ^(-(4/3:ℝ)):=le_mul_of_one_le_right kp.le span
  by_cases small:δ ≤ u₀
  · by_cases large:N ≤ L p
    · have h:=raw.near p pc small
      have a:=hn _ large
      have δn:0 ≤ (L p:ℝ):=Nat.cast_nonneg _
      have split:(L p:ℝ)^(5/4:ℝ)*(L p:ℝ)^(3/4:ℝ)=(L p:ℝ)^2 := by
        by_cases zz:L p=0
        · simp only [zz,Nat.cast_zero,Real.zero_rpow (by norm_num : (5/4:ℝ)≠0),zero_mul,zero_pow (by decide : 2≠0)]
        have plus:0<(L p:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero zz
        rw [←Real.rpow_add plus,show (5/4:ℝ)+3/4=2 by norm_num,Real.rpow_two]
      have upper:c*(δ*(L p:ℝ)^(3/4:ℝ)) ≤ A := by
        calc _ ≤ (weight critical alternatingFour 0 (L p)*(L p:ℝ)^(5/4:ℝ))*(δ*(L p:ℝ)^(3/4:ℝ)) :=
                mul_le_mul_of_nonneg_right a (mul_nonneg dp.le (Real.rpow_nonneg δn _))
             _ = δ*(L p:ℝ)^2*weight critical alternatingFour 0 (L p) := by rw [←split];ring
             _ ≤ A := h
      have lim:(L p:ℝ)^(3/4:ℝ) ≤ (A/c)/δ := by
        apply (le_div_iff₀ dp).mpr
        apply (le_div_iff₀ cp).mpr
        nlinarith only [upper]
      have power:=Real.rpow_le_rpow (Real.rpow_nonneg δn _) lim (by norm_num : (0:ℝ)≤4/3)
      rw [←Real.rpow_mul δn,show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one,
        Real.div_rpow (div_pos raw.cost cp).le dp.le,div_eq_mul_inv] at power
      change (L p:ℝ) ≤ k*δ^(-(4/3:ℝ))
      rw [Real.rpow_neg dp.le]
      exact power.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (Real.rpow_nonneg dp.le _)))
    have n: (L p:ℝ) ≤ N:=by exact_mod_cast (lt_of_not_ge large).le
    have MK:(N:ℝ) ≤ k := by linarith only [kn,show (0:ℝ) ≤ (M:ℝ) from Nat.cast_nonneg M]
    exact n.trans (MK.trans cheap)
  have n: (L p:ℝ) ≤ M:=by exact_mod_cast far p (lt_of_not_ge small)
  have MK:(M:ℝ) ≤ k := by linarith only [kn,show (0:ℝ) ≤ (N:ℝ) from Nat.cast_nonneg N]
  exact n.trans (MK.trans cheap)

#print axioms upper_characteristic_length
end KiwiLean.R404.Triangular.Nolin