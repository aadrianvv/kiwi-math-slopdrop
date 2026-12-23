import KiwiLean.R404.Dec23PairGuardCost
import KiwiLean.R404.Dec23ShortPairMass
/-! Global comparison, with no union bound over the number of mesh cells.
The price for all bad root sites is paid once, and the short-pair price
is a literal double counting of actually connected Bernoulli pairs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem short_root_mass_sum (I W:Finset Site)(ω:Config)(U:Set Site)(op:U⊆openSites ω)
    (idx:Site→ι)(far:ι→Finset ι)(M:ℕ)
    (close:∀z∈I,∀y∈W,idx y∉far (idx z)→latticeDist z y≤M):
    (∑z∈I,((W.filter (fun y=>idx y∉far (idx z) ∧ y∈sitePiece U z)).card:ℝ))≤nearRootPairs I W M ω:=by
  apply Finset.sum_le_sum
  intro z zi
  let D:=W.filter (fun y=>latticeDist z y≤M)
  let C:=W.filter (fun y=>idx y∉far (idx z) ∧ y∈sitePiece U z)
  have incl:C⊆D.filter (fun y=>ω∈sameClusterPair z y):=by
    intro y yy
    obtain ⟨yw,near,fromZ⟩:=Finset.mem_filter.mp yy
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨yw,close z zi y yw near⟩,fromZ.mono op⟩
  have E:((D.filter (fun y=>ω∈sameClusterPair z y)).card:ℝ)=
      ∑y∈D,(sameClusterPair z y).indicator (fun _=>(1:ℝ)) ω:=by
    change _=∑y∈D,if ω∈sameClusterPair z y then (1:ℝ) else 0
    rw [←Finset.sum_filter];simp
  exact ((Nat.cast_le.mpr (Finset.card_le_card incl)): (C.card:ℝ)≤_).trans_eq E

/-- This is quadratic only in the macroscopic root count, not in the old
fine-mesh area and not in the signed Bernoulli discrepancy. -/
theorem young_occupied_root {T E a h:ℝ}(E0:0≤E)(a0:0≤a)(hp:0<h):
    T*min 1 (a*E) ≤ h*T^2+a/(4*h)*E:=by
  let u:=min 1 (a*E)
  have u0:0≤u:=le_min zero_le_one (mul_nonneg a0 E0)
  have ub:u^2≤a*E:=by
    have H:=mul_le_mul_of_nonneg_left (min_le_left 1 (a*E)) u0
    simpa only [u,pow_two,mul_one] using H.trans (by simpa only [mul_one] using (min_le_right 1 (a*E)))
  have den:4*h≠0:=by positivity
  have E':a/(4*h)*E=(a*E)/(4*h):=by ring
  rw [E']
  have pos:0<4*h:=by positivity
  change T*u≤_
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ pos).mpr
  nlinarith only [sq_nonneg (2*h*T-u),ub]

#print axioms short_root_mass_sum
#print axioms young_occupied_root
end KiwiLean.R404.Triangular.RecordCross
end
