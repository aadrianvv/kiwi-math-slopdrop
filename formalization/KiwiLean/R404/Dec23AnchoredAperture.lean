import KiwiLean.R404.Dec23ThreeFromAnchoredQueries
import KiwiLean.R404.Dec23SingleStartArmPrice
import KiwiLean.R404.Dec23RawGridArmPower
import KiwiLean.R404.Dec23DyadicDepthRounding
/-! Close the local aperture: all needed unoriented annular prices
at a physical bias come from smaller-rank queries. The genuine triple
probability is derived by the critical one-arm envelope/FourReady
bootstrap, not treated as an extra moving but external estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal ArmScaleCost KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem smaller_true_annulus {Q:ShellQuery}{K:ℝ}{p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (k:ℕ) (kind:k=2 ∨ k=4) (x:Site) (s t:ℕ) (sp:1≤s) (st:s≤t) (small:t<Q.outer):
    phaseCost p k x s t≤K*((s:ℝ)/t)^(phaseExponent k s):=by
  let A:ShellQuery:=⟨x,k,s,t,kind,by omega,st⟩
  exact lower A (lower_outer_rank A Q small) p cp le_rfl

theorem small_rank_three_aperture {K M D:ℝ}(K1:1≤K) (env:CriticalEnvelope M D):
    ∃b:ℝ,0<b ∧ ∀(Q:ShellQuery) (p:Icc (0:ℝ) 1),(critical:ℝ)≤p→
       ((p:ℝ)-critical)*Q.scale≤b→WeightedLowerQueries Q p K anchorWeight→
       ∀x:Site,∀s t:ℕ,2≤s→s≤t→(t:ℝ)≤(Q.outer:ℝ)/2→
         (siteLaw p).real {w|ThreeAnnulus w x s t}≤tripleCoeff M D (annFourCost K)*((s:ℝ)/t)^(5/16:ℝ):=by
  let C:=pivotalSumConstant (completeCoeff M D (tripleCoeff M D (annFourCost K)))
  let P:=max 1 C
  have P1:1≤P:=le_max_left _ _
  have P0:=zero_lt_one.trans_le P1
  let b:=min (1/4:ℝ) P⁻¹
  have bp:0<b:=lt_min (by norm_num) (inv_pos.mpr P0)
  refine ⟨b,bp,?_⟩
  intro Q p cp dose lower
  have qpos:0<(Q.outer:ℝ):=Nat.cast_pos.mpr (Q.pos.trans_le Q.ordered)
  have qone:1≤(Q.outer:ℝ):=by exact_mod_cast (Q.pos.trans_le Q.ordered)
  have sc:1≤Q.scale:=Real.one_le_rpow qone (by norm_num)
  have posδ:=sub_nonneg.mpr cp
  have range:|(p:ℝ)-(critical:ℝ)|≤1/4:=by rw [abs_of_nonneg posδ];exact (le_mul_of_one_le_right posδ sc).trans (dose.trans (min_le_left _ _))
  have small:2*((Q.outer:ℝ)/4)<(Q.outer:ℝ):=by linarith
  have grow:((Q.outer:ℝ)/4)^(3/4:ℝ)≤Q.scale:=Real.rpow_le_rpow (by positivity) (by linarith only [qpos]) (by norm_num)
  have budget: |(p:ℝ)-(critical:ℝ)|*(C*((Q.outer:ℝ)/4)^(3/4:ℝ))≤1:=by
    rw [abs_of_nonneg posδ]
    calc _≤((p:ℝ)-critical)*(P*Q.scale):=mul_le_mul_of_nonneg_left
              (mul_le_mul (le_max_right _ _) grow (Real.rpow_nonneg (by positivity) _) P0.le) posδ
         _=(((p:ℝ)-critical)*Q.scale)*P:=by ring
         _≤P⁻¹*P:=mul_le_mul_of_nonneg_right (dose.trans (min_le_right _ _)) P0.le
         _=1:=inv_mul_cancel₀ P0.ne'
  intro x s t s2 st tQ
  exact actual_three_from_smaller K1 env lower cp small range budget x s t s2 st (by linarith only [tQ])

def dyadicRatio (e:ℝ):ℝ:=((2:ℝ)^e)⁻¹
def armBudget (K:ℝ):ℝ:=
  annFourCost K + annFourCost K * suffixBudget (K*(2:ℝ)^(5/2:ℝ)) (dyadicRatio 2-dyadicRatio (5/2)) 2 /
     (dyadicRatio (5/4)-dyadicRatio 2)

/-- The true multiple-arm positive pivot at any protected site costs
the *unregularized* four-arm power, assuming only smaller queries. -/
theorem smaller_queries_price_bulk {Q:ShellQuery}{K:ℝ}(K1:1≤K) (p:Icc (0:ℝ) 1) (cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (v:Board Q.center Q.outer) (N:ℕ)
    (small:geomGrid 3 N≤Q.outer)
    (room:boxAround v.val (geomGrid 3 N)⊆boxAround Q.center Q.outer∩(boxAround Q.center (Q.inner-1))ᶜ)
    (apart:Disjoint (boxAround v.val (geomGrid 3 N)) (boxAround Q.center Q.inner∪{y|latticeDist Q.center y=Q.outer})):
    (siteLaw p).real (shellTimeFlag Q.whites Q.center Q.inner Q.outer v.val)≤armBudget K*(dyadicRatio (5/4))^N:=by
  have four:=anchored_phase_to_grid (p:=p) 2 v.val K1 (by norm_num:0≤(5/4:ℝ)) 3 N (by decide)
    (fun t st h=> by simpa only [show phaseExponent 2 3=(5/4:ℝ) by norm_num [phaseExponent]] using smaller_true_annulus cp lower 2 (Or.inl rfl) v.val 3 t (by decide) st (h.trans_le small))
  have six:=raw_phase_to_grid (p:=p) 4 v.val K1 (by norm_num:0≤(5/2:ℝ)) 3 N (by decide)
    (fun s t s2 st h=> by simpa only [phaseExponent,ite_eq_right (by decide:(4:ℕ)≠2)] using smaller_true_annulus cp lower 4 (Or.inr rfl) v.val s t (by omega) st (h.trans_le small))
  have bound:Q.whites≤2+2:=by rcases Q.kind with k|k <;> omega
  have K0:=zero_le_one.trans K1
  exact anchored_local_pivot_price (k:=Q.whites) (m:=2) v (geomGrid 3) bound
      (geomGrid_strict (by decide:0<3)) (by norm_num [geomGrid])
      room apart p (mul_nonneg K0 (by positivity)) (mul_nonneg K0 (by positivity)) (by positivity)
      (exponent_grid_gap (by norm_num:(2:ℝ)<5/2)) (exponent_grid_gap (by norm_num:(5/4:ℝ)<2)) four six

#print axioms small_rank_three_aperture
#print axioms smaller_queries_price_bulk
end KiwiLean.R404.Triangular.ArmMenger