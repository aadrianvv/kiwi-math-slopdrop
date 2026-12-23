import KiwiLean.R404.Dec23GPSFrozenCenterCore

/-! No assumption that the cutoff Poisson cloud is simple. Two *different*
fired initially important sites cost two independent clocks, two independent
microscopic four-arm balls and a separate macroscopic annulus. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def frozen (i:Site) (s t:ℕ):Set Config:={w|wildcard i s t w (fun _=>false)}
def frozenCost (p:Bias) (s t:ℕ):ℝ:=(siteLaw p).real (frozen 0 s t)
def pairFired (i j:Site) (t:ℕ):PairEvent:=
  ({w:Config|physicalArms i t w}∩{w:Config|physicalArms j t w}) ×ˢ {a:Config|a i=true ∧ a j=true}

theorem frozen_shift_cost (p:Bias) (i:Site) (s t:ℕ):(siteLaw p).real (frozen i s t)=frozenCost p s t:=by
  have E:frozen i s t=shiftConfig i ⁻¹' frozen 0 s t:=by
    ext w;change wildcard i s t w (fun _=>false) ↔ wildcard 0 s t (shiftConfig i w) (fun _=>false)
    have no:shiftConfig i (fun _:Site=>false)=(fun _:Site=>false):=rfl
    simpa only [add_zero,no] using wildcard_shift i 0 s t w (fun _=>false)
  have m:MeasurableSet (frozen 0 s t):=(measurable_id.prodMk measurable_const) (wildcard_meas 0 s t)
  rw [E,←map_measureReal_apply (measurePreserving_shiftConfig p i).measurable m,(measurePreserving_shiftConfig p i).map_eq]
  rfl

theorem two_clocks (q:Bias) {i j:Site} (ne:i≠j):(siteLaw q).real {a:Config|a i=true ∧ a j=true}=(q:ℝ)^2:=by
  let μ:=(siteLaw q).prod (siteLaw q)
  have D:Disjoint ({i}:Set Site) {j}:=Set.disjoint_singleton.mpr ne
  have H:=disjoint_pair_price q q (finite_singleton i) (finite_singleton j) D (read_firing i) (read_firing j)
  rw [site_firing,site_firing] at H
  change μ.real (Prod.snd ⁻¹' {a:Config|a i=true ∧ a j=true})=(q:ℝ)*(q:ℝ) at H
  rwa [←Set.univ_prod,measureReal_prod_prod,probReal_univ,one_mul,←pow_two] at H

private theorem freads (i:Site) (s t:ℕ):twoReads (band i s t) (Prod.fst ⁻¹' frozen i s t):=
  fun _ _ e _=>wildcard_local e (fun _ _=>rfl)

theorem pair_fire_cost (p q:Bias) {i j:Site} {d h t:ℕ}
    (ne:i≠j) (op:1≤h) (small:2*h<d) (lo:d≤latticeDist i j) (hi:latticeDist i j≤2*d)
    (ends:4*d<t):
    ((siteLaw p).prod (siteLaw q)).real (pairFired i j t)≤
      (q:ℝ)^2*(frozenCost p 0 h)^2*frozenCost p (4*d) t:=by
  let A:=frozen i 0 h;let B:=frozen j 0 h;let C:=frozen i (4*d) t
  let P:=((siteLaw p).prod (siteLaw q)).real
  have AB:Disjoint (band i 0 h) (band j 0 h):=disjoint_left.mpr fun x a b=>by
    have H:=latticeDist_triangle i x j;rw [latticeDist_comm x j] at H
    have F:latticeDist i x≤h:=a.1;have G:latticeDist j x≤h:=b.1;omega
  have AC:Disjoint (band i 0 h) (band i (4*d) t):=disjoint_left.mpr fun _ a b=>b.2 ((show _ ≤h from a.1).trans (by omega))
  have BC:Disjoint (band j 0 h) (band i (4*d) t):=disjoint_left.mpr fun x a b=>b.2 (show latticeDist i x≤4*d by
    have H:=latticeDist_triangle i j x;have G:latticeDist j x≤h:=a.1;omega)
  have prod:=three_zone_price p q (finite_band _ _ _) (finite_band _ _ _) (finite_band _ _ _) AB AC BC (freads i 0 h) (freads j 0 h) (freads i (4*d) t)
  have marginal (S:Set Config):P (Prod.fst ⁻¹' S)=(siteLaw p).real S:=by
    dsimp only [P];rw [←Set.prod_univ,measureReal_prod_prod,probReal_univ,mul_one]
  change P (Prod.fst ⁻¹' ((A∩B)∩C))=P (Prod.fst ⁻¹' A)*P (Prod.fst ⁻¹' B)*P (Prod.fst ⁻¹' C) at prod
  rw [marginal,marginal,marginal,marginal] at prod
  have incl:({w:Config|physicalArms i t w}∩{w:Config|physicalArms j t w})⊆(A∩B)∩C:=by
    rintro w ⟨x,y⟩
    exact ⟨⟨(frozen_center i h w).mpr (physical_mono op (by omega) x),(frozen_center j h w).mpr (physical_mono op (by omega) y)⟩,
      wildcard_crop (Nat.zero_le _) (by omega) le_rfl ((frozen_center i t w).mpr x)⟩
  have bill:=(measureReal_mono (μ:=siteLaw p) incl).trans_eq prod
  dsimp only [A,B,C] at bill;simp_rw [frozen_shift_cost] at bill
  rw [pairFired,measureReal_prod_prod,two_clocks q ne]
  exact (mul_le_mul_of_nonneg_right bill (sq_nonneg _)).trans_eq (by ring)

theorem pair_fire_near (p q:Bias) {i j:Site} (ne:i≠j) (t:ℕ):
    ((siteLaw p).prod (siteLaw q)).real (pairFired i j t)≤(q:ℝ)^2*frozenCost p 0 t:=by
  have inc:({w:Config|physicalArms i t w}∩{w:Config|physicalArms j t w})⊆frozen i 0 t:=
    fun w h=>(frozen_center i t w).mpr h.1
  rw [pairFired,measureReal_prod_prod,two_clocks q ne,mul_comm ((q:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right ((measureReal_mono inc).trans_eq (frozen_shift_cost p i _ _)) (sq_nonneg _)

#print axioms pair_fire_cost
#print axioms pair_fire_near
end KiwiLean.R404.Triangular.GPSLocal
