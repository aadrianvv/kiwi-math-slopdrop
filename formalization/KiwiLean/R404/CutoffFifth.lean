import KiwiLean.R404.CutoffCritical
import KiwiLean.R404.FiveArea

/-! # The activated fifth channel

Use independence between short important arms, the exterior
three-by-two event and the clock. The resulting bound is summable
over the full observation frame, even when its size is quadratic. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger Real
open scoped ENNReal Topology Classical

def obstruction (r t : ℕ) :=
  frozen 0 0 r ∩ phaseEvent 3 0 (r+1) t

def extra (i : Site) (r t : ℕ) : Set (Config × Config) :=
  (shiftConfig i ⁻¹' obstruction r t) ×ˢ {a : Config | a i = true}

def FiveOrder (K : ℝ) : Prop :=
  ∀ s t : ℕ, 1 ≤ s → s ≤ t → phaseCost half 3 0 s t ≤ K*((s:ℝ)/t)^2

theorem obstruction_price {K L : ℝ} (k1 : 1 ≤ K) (l1 : 1 ≤ L)
    (fr : FrozenOrder K) (fv : FiveOrder L) {r t : ℕ} (rp : 1 ≤ r) (wide : r < t) :
    (siteLaw half).real (obstruction r t) ≤
      4*K*L*(r:ℝ)^(3/4:ℝ)/(t:ℝ)^2 := by
  have kp := zero_lt_one.trans_le k1
  have lp := zero_lt_one.trans_le l1
  have pr : (1:ℝ) ≤ r := by exact_mod_cast rp
  have pos := zero_lt_one.trans_le pr
  have rd : Pivotal.ReadsSites (boxAround 0 r) (frozen 0 0 r) :=
    fun _ _ he => wildcard_local (fun _ hz => he _ hz.1) (fun _ _ => rfl)
  have off : Disjoint (boxAround 0 r) (boxAround 0 t ∩ (boxAround 0 (r+1-1))ᶜ) :=
    disjoint_left.mpr fun _ h g => g.2 h
  rw [obstruction,Pivotal.measureReal_inter_of_reads half (finite_boxAround ..)
    ((finite_boxAround ..).subset inter_subset_left) off rd (shell_reads 3 0 (r+1) t)]
  have out := fv (r+1) t (by omega) wide
  rw [Nat.cast_add,Nat.cast_one] at out
  have small := fr 0 r rp
  rw [Nat.cast_zero,zero_add] at small
  have bound := mul_le_mul small out measureReal_nonneg (by positivity)
  refine bound.trans ?_
  have reduce : (((r:ℝ)+1)/(t:ℝ))^2 ≤ (2*(r:ℝ)/t)^2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity)) _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left reduce lp.le)
    (by positivity : 0 ≤ K*(1/(r:ℝ))^(5/4:ℝ))).trans_eq ?_
  rw [one_div,inv_rpow (by positivity)]
  have eq : (r:ℝ)^(5/4:ℝ)*(r:ℝ)^(3/4:ℝ) = (r:ℝ)^2 := by rw [←rpow_add pos];norm_num
  rw [div_pow,mul_pow,← eq]
  field_simp
  ring

theorem extra_price (i : Site) (q : Bias) (r t : ℕ) :
    ((siteLaw half).prod (siteLaw q)).real (extra i r t) =
      (siteLaw half).real (obstruction r t) * (q:ℝ) := by
  have rd : ReadsColors (boxAround 0 t ∩ (boxAround 0 (r+1-1))ᶜ)
      (phaseEvent 3 0 (r+1) t) :=
    fun {_ _} h => shell_reads _ _ _ _ _ _ (fun _ hx => h hx)
  have start : MeasurableSet (frozen 0 0 r) :=
    (measurable_id.prodMk measurable_const) (wildcard_meas 0 0 r)
  have m : MeasurableSet (obstruction r t) :=
    start.inter (rd.measurableSet ((finite_boxAround ..).subset inter_subset_left))
  have p := site_firing half q i
  change ((siteLaw half).prod (siteLaw q)).real
    (Prod.snd ⁻¹' {w : Config | w i = true}) = _ at p
  rw [← Set.univ_prod,measureReal_prod_prod,probReal_univ,one_mul] at p
  rw [extra,measureReal_prod_prod,← map_measureReal_apply
    (measurePreserving_shiftConfig half i).measurable m,(measurePreserving_shiftConfig half i).map_eq,p]

def extras (F : Finset Site) (r t : ℕ) := ⋃ i ∈ F, extra i r t

theorem extras_bound {K L : ℝ} (k1 : 1 ≤ K) (l1 : 1 ≤ L)
    (fr : FrozenOrder K) (fv : FiveOrder L) {r t : ℕ} (rp : 1 ≤ r) (wide : r < t)
    (F : Finset Site) (q : Bias) :
    ((siteLaw half).prod (siteLaw q)).real (extras F r t) ≤
      (F.card:ℝ) * (4*K*L*(r:ℝ)^(3/4:ℝ)/(t:ℝ)^2 * (q:ℝ)) := by
  refine ((measureReal_biUnion_finset_le ..).trans ?_)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => (extra_price ..).trans_le
    (mul_le_mul_of_nonneg_right (obstruction_price k1 l1 fr fv rp wide) q.property.1)

#print axioms extras_bound
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
