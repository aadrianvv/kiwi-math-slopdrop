import KiwiLean.R404.Dec23CriticalAnnularRatios
import KiwiLean.R404.Dec23FlexibleQueryWeight
/-! Critical initialization for the positive-pivotal induction of the original
four- and six-arm events. Fixed starts use (1.6); unbounded starts use only the
strictly weaker powers 1 and 5/2 from DGLZ Lemma 2.6(3). All threshold radii
and small-aspect cutoffs may depend on the arm order. No critical gluing
inequality, homogeneous stability assumption, or lower pivotal product is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Filter Pivotal PhysicalArm KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology BigOperators

/-- Only three genuine consequences of DGLZ are required; the cited theorem is
not itself encoded as an axiom. Radius r₀ may be large. -/
structure CriticalDiskOrders (D:ℝ→Set Site):Prop where
  fixed_four:∃S:ℝ,∀u:ℝ,S≤u→∃C:ℝ,∀ᶠ v:ℝ in atTop,weight D critical 4 u v * v^(5/4:ℝ)≤C
  coarse:∀(j:ℕ),j=4 ∨ j=6 → ∃S d:ℝ,0<d ∧ ∀u v:ℝ,S≤u→u<v→u/v≤d→
    weight D critical j u v≤(u/v)^(if j=4 then (1:ℝ) else 5/2)

theorem coarse_disk_all {D:ℝ→Set Site}{B:ℝ}(disks:DiskMasks D B) (orders:CriticalDiskOrders D)
    (k:ℕ) (kind:k=2 ∨ k=4):
    ∃A:ℝ,1≤A ∧ ∀x:Site,∀s t:ℕ,1≤s→s≤t→phaseCost critical k x s t≤A*((s:ℝ)/t)^(if k=2 then (1:ℝ) else 5/2):=by
  have jo:k+2=4 ∨ k+2=6:=by omega
  obtain ⟨S,d,dp,H⟩:=orders.coarse (k+2) jo
  let e:ℝ:=if k=2 then 1 else 5/2
  have eu:(if k+2=4 then (1:ℝ) else 5/2)=e:=by
    have hk:k+2=4 ↔ k=2:=by omega
    simp only [e,hk]
  have e0:0≤e:=by dsimp only [e];split <;> norm_num
  let c:=max 1 (d^e)⁻¹
  have c1:1≤c:=le_max_left _ _
  apply late_disk_to_all_annuli disks k (by omega) critical (S:=max 1 S) (C:=c) e0
  intro u v su uv
  have up:0<u:=zero_lt_one.trans_le ((le_max_left _ _).trans su)
  have vp:=up.trans uv
  have yp:=Real.rpow_pos_of_pos (div_pos up vp) e
  by_cases sm:u/v≤d
  · have h:=H u v ((le_max_right _ _).trans su) uv sm
    rw [eu] at h
    exact h.trans (le_mul_of_one_le_left yp.le c1)
  · apply (show weight D critical (k+2) u v≤1 from measureReal_le_one).trans
    have dd:=Real.rpow_pos_of_pos dp e
    calc (1:ℝ)=(d^e)⁻¹*d^e:=(inv_mul_cancel₀ dd.ne').symm
         _≤c*(u/v)^e:=mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow dp.le (lt_of_not_ge sm).le e0) dd.le (zero_le_one.trans c1)

theorem fixed_disk_to_small_box {D:ℝ→Set Site}{B:ℝ}(disks:DiskMasks D B) (orders:CriticalDiskOrders D):
    ∃A:ℝ,1≤A ∧ ∀x:Site,∀s t:ℕ,1≤s→s≤3→s≤t→phaseCost critical 2 x s t≤A*((s:ℝ)/t)^(5/4:ℝ):=by
  obtain ⟨S,H⟩:=orders.fixed_four
  let m:=max 3 ⌈S⌉₊
  let d:=padding B
  have m3:3≤m:=le_max_left _ _
  have mr:(1:ℝ)≤m:=by exact_mod_cast (show 1≤m by omega)
  have mS:S≤(m:ℝ):=(Nat.le_ceil S).trans (by exact_mod_cast (le_max_right 3 ⌈S⌉₊))
  have d1:(1:ℝ)≤d:=(by norm_num:(1:ℝ)≤8).trans (padding_ge_eight disks.error_nonneg)
  have dp:=zero_lt_one.trans_le d1
  obtain ⟨C,V⟩:=H (d*m) (mS.trans (le_mul_of_one_le_left (zero_le_one.trans mr) d1))
  obtain ⟨v0,V0⟩:=eventually_atTop.mp V
  let U:=max (2*d^2*(m:ℝ)) (v0*d)
  let A:=max 1 (max (C*d^(5/4:ℝ)) ((max U 1)^(5/4:ℝ)))
  have A1:1≤A:=le_max_left _ _
  have A0:=zero_le_one.trans A1
  refine ⟨A,A1,?_⟩
  intro x s t s1 s3 st
  have sr:(1:ℝ)≤s:=by exact_mod_cast s1
  have tr:0<(t:ℝ):=by exact_mod_cast (zero_lt_one.trans_le (s1.trans st))
  have raw:phaseCost critical 2 x s t*(t:ℝ)^(5/4:ℝ)≤A:=by
    by_cases large:U≤(t:ℝ)
    · have band:2*d^2*(m:ℝ)≤(t:ℝ):=(le_max_left _ _).trans large
      have late:v0≤(t:ℝ)/d:=(le_div_iff₀ dp).mpr ((le_max_right _ _).trans large)
      have clip:=all_colours_to_euclidean disks 2 (by decide) critical x (s3.trans m3) (by omega:1≤m) band
      have v:=V0 ((t:ℝ)/d) late
      exact (four_cost dp tr v clip).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have P:phaseCost critical 2 x s t≤1:=measureReal_le_one
      exact ((mul_le_of_le_one_left (Real.rpow_nonneg tr.le _) P).trans
        (Real.rpow_le_rpow tr.le ((lt_of_not_ge large).le.trans (le_max_left _ _)) (by norm_num))).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [Real.div_rpow (zero_le_one.trans sr) tr.le,←mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos tr _)]
  exact raw.trans (le_mul_of_one_le_right A0 (Real.one_le_rpow sr (by norm_num)))

/-- The actual critical estimates for balanced four arms and for
the asymmetric six-arm shortcut event. The stronger exponent on
macroscopic four arms pays for separation along a cut. -/
structure CriticalPrices : Prop where
  micro : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ 3 → s ≤ t →
    phaseCost critical 2 x s t ≤ K*((s:ℝ)/t)^(5/4:ℝ)
  four : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
    phaseCost critical 2 x s t ≤ K*((s:ℝ)/t)^(9/8:ℝ)
  six : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
    phaseCost critical 4 x s t ≤ K*((s:ℝ)/t)^(33/16:ℝ)

def AnchorInitialization : Prop :=
  ∀ floor : ℝ, ∃ K : ℝ, floor ≤ K ∧ 1 ≤ K ∧
    ∀ Q : ShellQuery, (siteLaw critical).real Q.event ≤ (K/2)*anchorWeight Q

private theorem from_estimates
    (micro : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ 3 → s ≤ t →
      phaseCost critical 2 x s t ≤ K*((s:ℝ)/t)^(5/4:ℝ))
    (four : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical 2 x s t ≤ K*((s:ℝ)/t)^(1:ℝ))
    (six : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical 4 x s t ≤ K*((s:ℝ)/t)^(33/16:ℝ)) : AnchorInitialization := by
  intro floor
  obtain ⟨H,_,h⟩ := micro
  obtain ⟨C,_,c⟩ := four
  obtain ⟨E,_,e⟩ := six
  let M:=max 1 (max H (max C E))
  let K:=max floor (2*M)
  have upper:M≤K/2:=by have z:2*M≤K:=le_max_right _ _;linarith
  have M1:1≤M:=le_max_left _ _
  refine ⟨K,le_max_left _ _,by linarith only [M1,upper],?_⟩
  intro Q
  have factor(Q':ℝ) (small:Q'≤M):Q'*anchorWeight Q≤K/2*anchorWeight Q:=
    mul_le_mul_of_nonneg_right (small.trans upper) (anchorWeight_pos Q).le
  change phaseCost critical Q.whites Q.center Q.inner Q.outer≤_
  rcases Q.kind with tw|fo
  · rw [tw]
    by_cases small:Q.inner≤3
    · have wh:anchorWeight Q=((Q.inner:ℝ)/Q.outer)^(5/4:ℝ):=by simp [anchorWeight,phaseExponent,tw,small]
      calc _≤H*anchorWeight Q:=by rw [wh];exact h Q.center Q.inner Q.outer Q.pos small Q.ordered
           _≤_:=factor H ((le_max_left _ _).trans (le_max_right _ _))
    · have wh:anchorWeight Q=((Q.inner:ℝ)/Q.outer)^(1:ℝ):=by simp [anchorWeight,phaseExponent,tw,small]
      calc _≤C*anchorWeight Q:=by rw [wh];exact c Q.center Q.inner Q.outer Q.pos Q.ordered
           _≤_:=factor C (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · rw [fo]
    have wh:anchorWeight Q=((Q.inner:ℝ)/Q.outer)^(33/16:ℝ):=by simp [anchorWeight,phaseExponent,fo]
    calc _≤E*anchorWeight Q:=by rw [wh];exact e Q.center Q.inner Q.outer Q.pos Q.ordered
         _≤_:=factor E (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

theorem CriticalPrices.anchor (prices : CriticalPrices) : AnchorInitialization := by
  refine from_estimates prices.micro ?_ prices.six
  obtain ⟨K,K1,pay⟩ := prices.four
  refine ⟨K,K1,?_⟩
  intro x s t sp st
  apply (pay x s t sp st).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans K1)
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (show 0 < t by omega)
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_le_one tp).mpr (by exact_mod_cast st)) (by norm_num)

theorem critical_anchor_initialization {D:ℝ→Set Site}{B:ℝ}(disks:DiskMasks D B) (orders:CriticalDiskOrders D)
    (floor:ℝ):∃K:ℝ,floor≤K ∧ 1≤K ∧ ∀Q:ShellQuery,(siteLaw critical).real Q.event≤(K/2)*anchorWeight Q:=by
  refine from_estimates (fixed_disk_to_small_box disks orders)
    (coarse_disk_all disks orders 2 (Or.inl rfl)) ?_ floor
  obtain ⟨K,K1,pay⟩ := coarse_disk_all disks orders 4 (Or.inr rfl)
  refine ⟨K,K1,?_⟩
  intro x s t sp st
  apply (pay x s t sp st).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans K1)
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (show 0 < t by omega)
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_le_one tp).mpr (by exact_mod_cast st)) (by norm_num)

#print axioms CriticalPrices.anchor
#print axioms fixed_disk_to_small_box
#print axioms critical_anchor_initialization
end KiwiLean.R404.Triangular.ArmMenger