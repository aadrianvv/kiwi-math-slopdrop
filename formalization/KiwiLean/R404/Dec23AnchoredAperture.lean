import KiwiLean.R404.Dec23FlexibleQueryWeight
import KiwiLean.R404.Dec23SingleStartArmPrice
import KiwiLean.R404.Dec23DyadicDepthRounding
/-! Exact anchored costs and genuine compressed local positive-pivot bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal ArmScaleCost KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def rootFourCoeff (K:ℝ):ℝ:=K*(2:ℝ)^(5/4:ℝ)

theorem rootFourCoeff_ge {K:ℝ}(K1:1≤K):1≤rootFourCoeff K:=
  one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow (by norm_num) (by norm_num))

theorem smaller_true_annulus {Q:ShellQuery}{K:ℝ}{p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (k:ℕ) (kind:k=2 ∨ k=4) (x:Site) (s t:ℕ) (sp:1≤s) (st:s≤t) (small:t<Q.outer):
    phaseCost p k x s t≤K*((s:ℝ)/t)^(phaseExponent k s):=by
  let A:ShellQuery:=⟨x,k,s,t,kind,by omega,st⟩
  exact lower A (lower_outer_rank A Q small) p cp le_rfl

def dyadicRatio (e:ℝ):ℝ:=((2:ℝ)^e)⁻¹
def armBudget (K:ℝ):ℝ:=
  rootFourCoeff K + rootFourCoeff K * suffixBudget (K*(2:ℝ)^(33/16:ℝ)) (dyadicRatio 2-dyadicRatio (33/16)) 2 /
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
  have six:=raw_phase_to_grid (p:=p) 4 v.val K1 (by norm_num:0≤(33/16:ℝ)) 3 N (by decide)
    (fun s t s2 st h=> by simpa only [phaseExponent,ite_eq_right (by decide:(4:ℕ)≠2)] using smaller_true_annulus cp lower 4 (Or.inr rfl) v.val s t (by omega) st (h.trans_le small))
  have bound:Q.whites≤2+2:=by rcases Q.kind with k|k <;> omega
  have K0:=zero_le_one.trans K1
  exact anchored_local_pivot_price (k:=Q.whites) (m:=2) v (geomGrid 3) bound
      (geomGrid_strict (by decide:0<3)) (by norm_num [geomGrid])
      room apart p (mul_nonneg K0 (by positivity)) (mul_nonneg K0 (by positivity)) (by positivity:0≤((2:ℝ)^(33/16:ℝ))⁻¹)
      (exponent_grid_gap (by norm_num:(2:ℝ)<33/16)) (exponent_grid_gap (by norm_num:(5/4:ℝ)<2)) four six

#print axioms smaller_queries_price_bulk
end KiwiLean.R404.Triangular.ArmMenger