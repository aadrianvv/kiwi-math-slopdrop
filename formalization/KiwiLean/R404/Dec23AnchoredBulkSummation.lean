import KiwiLean.R404.DyadicPivotalCount
import KiwiLean.R404.TriangularReservoirScale
/-! Genuine radial sum, including the sharper root count needed when
the outer gate uses only exponent one and the inner gate keeps 5/4.
Uniform in the center and in the actual set of sites used in Russo. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Finset Real
open scoped BigOperators Classical

def shellDistance (c x:Site):ℝ:=1+(latticeDist c x:ℝ)

theorem shellDistance_count (A:Finset Site) (c:Site){L:ℝ}(L1:1≤L):
    ((A.filter fun x=>shellDistance c x<L).card:ℝ)≤9*L^2:=by
  let F:=A.filter fun x=>shellDistance c x<L
  let n:=⌊L⌋₊
  have sub:(F:Set Site)⊆boxAround c n:=by
    intro x hx
    have low:shellDistance c x<L:=(mem_filter.mp hx).2
    exact (Nat.le_floor_iff (zero_le_one.trans L1)).mpr (by unfold shellDistance at low;linarith only [low])
  have card:=Set.ncard_le_ncard sub (finite_boxAround c n)
  rw [Set.ncard_coe_finset,ncard_boxAround] at card
  have cap:(F.card:ℝ)≤(2*(n:ℝ)+1)^2:=by exact_mod_cast card
  have nr:(n:ℝ)≤L:=Nat.floor_le (zero_le_one.trans L1)
  exact (cap.trans (pow_le_pow_left₀ (by positivity) (show 2*(n:ℝ)+1≤3*L by linarith only [L1,nr]) 2)).trans_eq (by ring)

def radialBudget (e:ℝ):ℝ:=9*dyadicCountConstant e 2*(2:ℝ)^(2-e)

theorem radial_weight_sum (A:Finset Site) (c:Site){T:ℕ}(T1:1≤T) (incl:(A:Set Site)⊆boxAround c T)
    {e:ℝ}(e0:0≤e) (e2:e<2):
    (∑x∈A,shellDistance c x^(-e))≤radialBudget e*(T:ℝ)^(2-e):=by
  have Tr:(1:ℝ)≤T:=by exact_mod_cast T1
  have bounds(x:Site) (hx:x∈A):1≤shellDistance c x ∧ shellDistance c x≤2*(T:ℝ):=by
    have rad:latticeDist c x≤T:=incl hx
    have r:(latticeDist c x:ℝ)≤T:=by exact_mod_cast rad
    exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by unfold shellDistance;linarith only [Tr,r]⟩
  have h:=dyadic_weight_sum A (shellDistance c) (a:=e) (b:=2) (C:=9) (R:=2*(T:ℝ)) e0 e2 (by norm_num)
    (by linarith only [Tr]) bounds (fun L h _=>by simpa only [Real.rpow_two] using shellDistance_count A c h)
  simpa only [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (Nat.cast_nonneg T),radialBudget,mul_assoc] using h

/-- The extra d^{-1/4} relative to a variable-start gate is summable
with the correct T^{-1/2}, not a logarithmic loss. -/
theorem anchored_bulk_sum (A:Finset Site) (c:Site){T:ℕ}(T1:1≤T) (incl:(A:Set Site)⊆boxAround c T)
    (f:Site→ℝ){C:ℝ}(C0:0≤C) (point:∀x∈A,f x≤(C/(T:ℝ))*shellDistance c x^(-(3/2:ℝ))):
    (∑x∈A,f x)≤(C*radialBudget (3/2))*(T:ℝ)^(-(1/2:ℝ)):=by
  have tp:0<(T:ℝ):=Nat.cast_pos.mpr (zero_lt_one.trans_le T1)
  have pay:=radial_weight_sum A c T1 incl (e:=3/2) (by norm_num) (by norm_num)
  calc _≤∑x∈A,(C/(T:ℝ))*shellDistance c x^(-(3/2:ℝ)):=sum_le_sum point
       _=(C/(T:ℝ))*∑x∈A,shellDistance c x^(-(3/2:ℝ)):=(Finset.mul_sum _ _ _).symm
       _≤_:=mul_le_mul_of_nonneg_left pay (div_nonneg C0 tp.le)
       _= _:=by
         have combine:(T:ℝ)⁻¹*(T:ℝ)^(2-3/2:ℝ)=(T:ℝ)^(-(1/2:ℝ)):=by
           rw [←Real.rpow_neg_one,←Real.rpow_add tp];norm_num
         rw [←combine,div_eq_mul_inv];ring

#print axioms radial_weight_sum
#print axioms anchored_bulk_sum
end KiwiLean.R404.Triangular.ArmMenger