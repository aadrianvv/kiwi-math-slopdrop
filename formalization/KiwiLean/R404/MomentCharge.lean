import KiwiLean.R404.MomentSupport
import KiwiLean.R404.Dec23ArmPriceReads

/-! # Independent four-arm charges on the new annuli -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

open Real

def hit (A : Finset Site) (t : ℕ) : Set Config := {w | ∀ i ∈ A, physicalArms i t w}

def checkSite (d : ℕ) (h : Site → ℕ) (i : Site) : Set Config :=
  if h i < d/4 then frozen i (h i) (d/4) else univ

def checks (X : Finset Site) (d : ℕ) (h : Site → ℕ) : Set Config :=
  {w | ∀ i ∈ X, w ∈ checkSite d h i}

def charge (K : ℝ) (d : ℕ) (h : Site → ℕ) (i : Site) : ℝ :=
  K*8^(5/4:ℝ) * ((h i:ℝ)+1)^(5/4:ℝ) * (d:ℝ)^(-(5/4:ℝ))

theorem charge_nn {K : ℝ} (k1 : 1 ≤ K) (d : ℕ) (h : Site → ℕ) (i : Site) :
    0 ≤ charge K d h i := by
  have kp := zero_lt_one.trans_le k1
  unfold charge
  positivity

theorem hit_check {X A B : Finset Site} (x : X ⊆ A) (b : B ⊆ A) {d t : ℕ}
    (dt : d/4 ≤ t) (h : Site → ℕ) : hit A t ⊆ checks X d h ∩ hit B t := by
  intro w yes
  refine ⟨?_,fun i hi => yes i (b hi)⟩
  intro i hi
  unfold checkSite
  split
  · next le =>
      exact ⟨w,fun _ _ bad => (bad rfl).elim,physical_mono (by omega) dt (yes i (x hi))⟩
  exact mem_univ _

theorem reads_check (d : ℕ) (h : Site → ℕ) (i : Site) :
    Pivotal.ReadsSites (band i (h i) (d/4)) (checkSite d h i) := by
  intro a b same
  unfold checkSite
  split
  · exact wildcard_local (fun {x} hx => same x hx) (fun {_} _ => rfl)
  exact Iff.rfl

theorem reads_checks (X : Finset Site) (d : ℕ) (h : Site → ℕ) :
    Pivotal.ReadsSites (rings X d h) (checks X d h) := by
  intro a b same
  apply forall₂_congr
  intro i hi
  exact reads_check d h i a b (fun x hx => same x (mem_iUnion₂.mpr ⟨i,hi,hx⟩))

theorem site_price {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {d : ℕ} (dp : 1 ≤ d) (h : Site → ℕ) (i : Site) :
    (siteLaw half).real (checkSite d h i) ≤ charge K d h i := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast dp
  have kp := zero_lt_one.trans_le k1
  have eq : charge K d h i = K * (8*((h i:ℝ)+1)/d)^(5/4:ℝ) := by
    rw [charge,div_rpow (by positivity) pos.le,mul_rpow (by norm_num) (by positivity),
      rpow_neg pos.le]
    ring
  rw [eq,checkSite]
  split
  · next lt =>
    rw [frozen_shift_cost]
    apply (fr _ _ lt).trans
    apply mul_le_mul_of_nonneg_left _ kp.le
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    have qp : 0 < (↑(d/4:ℕ):ℝ) := by exact_mod_cast (show 0 < d/4 by omega)
    rw [div_le_div_iff₀ qp pos]
    have bound : (d:ℝ) ≤ 8*(↑(d/4:ℕ):ℝ) := by exact_mod_cast (show d ≤ 8*(d/4) by omega)
    nlinarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ (h i:ℝ)+1 by positivity)]
  next ge =>
    refine measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le k1
      (one_le_rpow ((one_le_div pos).mpr ?_) (by norm_num)))
    exact_mod_cast (show d ≤ 8*(h i+1) by omega)

theorem checks_price {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {d : ℕ} (dp : 1 ≤ d) {X : Finset Site} (sp : Spaced X d) (h : Site → ℕ) :
    (siteLaw half).real (checks X d h) ≤ ∏ i ∈ X, charge K d h i := by
  induction X using Finset.induction_on with
  | empty => simp [checks]
  | @insert i X hi ih =>
    have prev : Spaced X d := fun j hj k hk => sp j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk)
    have off : Disjoint (band i (h i) (d/4)) (rings X d h) := by
      apply disjoint_left.mpr
      intro p hp hx
      obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp hx
      have ne : i ≠ j := by rintro rfl;contradiction
      exact disjoint_left.mp (peer_disjoint dp (sp i (Finset.mem_insert_self _ _)
        j (Finset.mem_insert_of_mem hj) ne) h) hp b
    have eq : checks (insert i X) d h = checkSite d h i ∩ checks X d h := by
      ext;simp [checks]
    rw [eq,Finset.prod_insert hi,Pivotal.measureReal_inter_of_reads half (finite_band ..)
      (rings_finite ..) off (reads_check d h i) (reads_checks X d h)]
    exact mul_le_mul (site_price k1 fr dp h i) (ih prev) measureReal_nonneg (charge_nn k1 ..)

theorem intersection_price {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {d : ℕ} (dp : 1 ≤ d) {A X : Finset Site} (sp : Spaced A d) (sub : X ⊆ A)
    {U : Set Site} (fin : U.Finite) {h : Site → ℕ} (cov : Covered A d h U)
    {E : Set Config} (read : Pivotal.ReadsSites U E) :
    (siteLaw half).real (E ∩ checks X d h) ≤
      (siteLaw half).real E * ∏ i ∈ X, charge K d h i := by
  rw [Pivotal.measureReal_inter_of_reads half fin (rings_finite ..)
    ((prior_disjoint sp cov).mono_right (rings_mono sub d h)) read (reads_checks X d h)]
  exact mul_le_mul_of_nonneg_left (checks_price k1 fr dp
    (fun i hi j hj => sp i (sub hi) j (sub hj)) h) measureReal_nonneg

#print axioms intersection_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
