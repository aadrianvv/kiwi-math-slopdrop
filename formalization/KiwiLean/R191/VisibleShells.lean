import KiwiLean.R191.FacetMoment
import Mathlib.Tactic.FieldSimp

/-!
# R191 §5: charging visible supporting cuts to finitely many shells

For a fixed sample an oriented supporting cut has a least dyadic upper
threshold, no larger than `2^n/n`. Its volume and its unit charge both
transfer to the same shell. No general-position claim about random samples
is made here: affine independence of x with each defining tuple is explicit.
-/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n d : ℕ}

/-- A supporting hyperplane through the specified points with x on the
strict exterior side. It need not be normalized. -/
def visibleAt (z : E × (Fin n → E)) (I : Finset (Fin n)) : Prop :=
  ∃ p : CutParams E, p.2 < p.1 z.1 ∧ (∀ i, p.1 (z.2 i) ≤ p.2) ∧
    ∀ i ∈ I, p.2 = p.1 (z.2 i)

/-- The closed cap of a supporting cut. -/
def exteriorCap (K : Set E) (p : CutParams E) : Set E :=
  {z | z ∈ K ∧ p.2 ≤ p.1 z}

/-- Make the cut parameters unit length without changing any of the
strict, weak or tight tests. -/
theorem normalize_visible_cut {p : CutParams E} {x : E} (h : p.2 < p.1 x) :
    ∃ r : CutParams E, r ∈ Metric.sphere 0 1 ∧ r.2 < r.1 x ∧
      (∀ y, r.1 y ≤ r.2 ↔ p.1 y ≤ p.2) ∧ (∀ y, r.2 = r.1 y ↔ p.2 = p.1 y) ∧
      (∀ y, r.2 ≤ r.1 y ↔ p.2 ≤ p.1 y) := by
  have hp : p ≠ 0 := by intro he; simp [he] at h
  have hn := norm_pos_iff.mpr hp
  refine ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  · exact mul_lt_mul_of_pos_left h (inv_pos.mpr hn)
  · intro y
    exact mul_le_mul_iff_right₀ (inv_pos.mpr hn)
  · intro y
    exact mul_right_inj' (inv_ne_zero hn.ne')
  · intro y
    exact mul_le_mul_iff_right₀ (inv_pos.mpr hn)

/-- Existence of a shell, including zero-volume and first-shell cases. -/
theorem exists_dyadic_shell (hn : 1 ≤ n) {v : ℝ} (hv : v ≤ 1) :
    ∃ j ∈ range (n+1), v ≤ (2:ℝ)^j/n ∧
      (n*((2:ℝ)^j/n) ≤ 1 ∨ (2:ℝ)^j/n/2 < v) := by
  classical
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have he : ∃ j : ℕ, v ≤ (2:ℝ)^j/n := by
    refine ⟨n,hv.trans ((le_div_iff₀ hn₀).mpr ?_)⟩
    rw [one_mul]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  let j := Nat.find he
  have hj : v ≤ (2:ℝ)^j/n := Nat.find_spec he
  have hjn : j ≤ n := by
    refine Nat.find_min' he (hv.trans ((le_div_iff₀ hn₀).mpr ?_))
    rw [one_mul]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le hjn),hj,?_⟩
  by_cases hj₀ : j = 0
  · left
    rw [hj₀,pow_zero]
    exact le_of_eq (by field_simp)
  · right
    have hh := lt_of_not_ge (Nat.find_min he (show j-1 < j by omega))
    have heq : (2:ℝ)^j/n/2 = (2:ℝ)^(j-1)/n := by
      rw [show (2:ℝ)^j = (2:ℝ)^(j-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    exact heq.trans_lt hh

variable [MeasurableSpace E] (μ : Measure E)

/-- The total dyadic charge for one old sample and one fresh point. -/
def shellMass (K : Set E) (d : ℕ) (z : E × (Fin n → E)) : ℝ :=
  ∑ j ∈ range (n+1), (2:ℝ)^j * shellCount d (facetEvent μ K ((2:ℝ)^j/n)) z

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] {K : Set E}

theorem visible_cut_in_shell (hvol : μ K = 1) (hn : 1 ≤ n) {z : E × (Fin n → E)}
    (hx : z.1 ∈ K) (hy : ∀ i, z.2 i ∈ K)
    {I : Finset (Fin n)} (ha : AffineIndependent ℝ (facetTuple I z))
    {p : CutParams E} (hout : p.2 < p.1 z.1) (hs : ∀ i, p.1 (z.2 i) ≤ p.2)
    (ht : ∀ i ∈ I, p.2 = p.1 (z.2 i)) :
    ∃ j ∈ range (n+1), z ∈ facetEvent μ K ((2:ℝ)^j/n) I ∧
      μ.real (exteriorCap K p) ≤ (2:ℝ)^j/n := by
  obtain ⟨r,hr,hx',hs',ht',he⟩ := normalize_visible_cut hout
  have hne : r ≠ 0 := by intro h; simp [h] at hx'
  let S := {y | y ∈ K ∧ r.2 < r.1 y}
  have eq : μ (exteriorCap K p) = μ S := by
    rw [show exteriorCap K p = {y | y ∈ K ∧ r.2 ≤ r.1 y} by ext y; simp [exteriorCap,he]]
    exact measure_cut_eq_strict μ K hne
  have hle : μ S ≤ 1 := (measure_mono (show S ⊆ K from fun _ h => h.1)).trans_eq hvol
  have hfin : μ S ≠ ∞ := (hle.trans_lt ENNReal.one_lt_top).ne
  have hreal : (μ S).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  obtain ⟨j,hj,hv,hlo⟩ := exists_dyadic_shell hn hreal
  refine ⟨j,hj,?_,by rw [Measure.real_def,eq]; exact hv⟩
  have hu : μ S ≤ ENNReal.ofReal ((2:ℝ)^j/n) :=
    (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal hv)
  refine (mem_facetEvent μ K _).mpr ⟨r,⟨hr,hu⟩,hx,fun i => ⟨hy i,(hs' _).mpr (hs i)⟩,
    fun i hi => (ht' _).mpr (ht i hi),ha,hx',?_⟩
  rcases hlo with h|h
  · exact Or.inl h
  · exact Or.inr ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).mpr h)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Each defining set is charged to just one eligible shell; the right hand
side may also count other visible sets. -/
theorem sum_charge_le_shellMass {z : E × (Fin n → E)}
    {V : Finset (Finset (Fin n))} (hsize : ∀ I ∈ V, I.card = d)
    {f : Finset (Fin n) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ I ∈ V, ∃ j ∈ range (n+1), z ∈ facetEvent μ K ((2:ℝ)^j/n) I ∧ f I ≤ a * 2^j) :
    ∑ I ∈ V, f I ≤ a * shellMass μ K d z := by
  let g (I : Finset (Fin n)) (j : ℕ) :=
    a * ((2:ℝ)^j * (facetEvent μ K ((2:ℝ)^j/n) I).indicator (1 : E × (Fin n → E) → ℝ) z)
  have hn (I : Finset (Fin n)) (j : ℕ) : 0 ≤ g I j := by
    exact mul_nonneg ha (mul_nonneg (by positivity)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  calc
    _ ≤ ∑ I ∈ V, ∑ j ∈ range (n+1), g I j := by
      refine sum_le_sum fun I hI => ?_
      obtain ⟨j,hj,hmem,hc⟩ := h I hI
      refine le_trans ?_ (single_le_sum (fun j _ => hn I j) hj)
      simpa only [g, Set.indicator_of_mem hmem, Pi.one_apply, mul_one] using hc
    _ ≤ ∑ I ∈ (univ : Finset (Fin n)).powersetCard d, ∑ j ∈ range (n+1), g I j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sum_nonneg fun j _ => hn _ j)
      exact fun I hI => mem_powersetCard.mpr ⟨subset_univ _,hsize I hI⟩
    _ = _ := by
      rw [sum_comm]
      simp only [shellMass, shellCount, g, Finset.mul_sum]

/-- Every visible d-set costs at least one unit of shell mass. -/
theorem visible_card_le_shellMass (hvol : μ K = 1) (hn : 1 ≤ n) {z : E × (Fin n → E)}
    (hx : z.1 ∈ K) (hy : ∀ i, z.2 i ∈ K)
    {V : Finset (Finset (Fin n))} (hsize : ∀ I ∈ V, I.card = d)
    (ha : ∀ I ∈ V, AffineIndependent ℝ (facetTuple I z))
    (hv : ∀ I ∈ V, visibleAt z I) :
    (V.card : ℝ) ≤ shellMass μ K d z := by
  have h : ∀ I ∈ V, ∃ j ∈ range (n+1), z ∈ facetEvent μ K ((2:ℝ)^j/n) I ∧
      (1:ℝ) ≤ 1 * 2^j := by
    intro I hI
    obtain ⟨p,hout,hs,ht⟩ := hv I hI
    obtain ⟨j,hj,hmem,_⟩ := visible_cut_in_shell μ hvol hn hx hy (ha I hI) hout hs ht
    exact ⟨j,hj,hmem,by simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))⟩
  simpa using sum_charge_le_shellMass μ (f := fun _ => 1) hsize zero_le_one h



/-- If the gained volume is covered by the supporting caps, then its
measure is bounded by the dyadic mass divided by n. -/
theorem covered_volume_le_shellMass (hvol : μ K = 1) (hn : 1 ≤ n) {z : E × (Fin n → E)}
    (hx : z.1 ∈ K) (hy : ∀ i, z.2 i ∈ K)
    {V : Finset (Finset (Fin n))} (hsize : ∀ I ∈ V, I.card = d)
    (ha : ∀ I ∈ V, AffineIndependent ℝ (facetTuple I z))
    (p : Finset (Fin n) → CutParams E)
    (hcut : ∀ I ∈ V, (p I).2 < (p I).1 z.1 ∧ (∀ i, (p I).1 (z.2 i) ≤ (p I).2) ∧
      ∀ i ∈ I, (p I).2 = (p I).1 (z.2 i))
    {D : Set E} (hcover : D ⊆ ⋃ I ∈ V, exteriorCap K (p I)) :
    μ.real D ≤ 1/n * shellMass μ K d z := by
  have hs : (⋃ I ∈ V, exteriorCap K (p I)) ⊆ K := by
    intro x h
    obtain ⟨I, hI⟩ := Set.mem_iUnion.mp h
    obtain ⟨_, hx'⟩ := Set.mem_iUnion.mp hI
    exact hx'.1
  have hfin := (measure_mono hs).trans_lt (by simp [hvol] : μ K < ∞)
  refine (measureReal_mono hcover hfin.ne).trans ((measureReal_biUnion_finset_le
    V (fun I => exteriorCap K (p I))).trans ?_)
  refine sum_charge_le_shellMass μ (z := z) hsize (by positivity) ?_
  intro I hI
  obtain ⟨hout,hside,ht⟩ := hcut I hI
  obtain ⟨j,hj,hmem,hv⟩ := visible_cut_in_shell μ hvol hn hx hy (ha I hI) hout hside ht
  exact ⟨j,hj,hmem,hv.trans_eq (by ring)⟩

end KiwiLean.R191
