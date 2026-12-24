import KiwiLean.R404.MomentRows

/-! # The uniform factorial bound for critical pivotal counts -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

def expand (W : Finset Site) (p : Finset Site → ℝ) : ℕ → Finset Site → ℝ
  | 0,A => p A
  | k+1,A => ∑ i ∈ W, expand W p k (insert i A)

def ladder (C : ℝ) (m k : ℕ) := C^k * ((m+1).ascFactorial k:ℝ)

theorem ladder_nn {C : ℝ} (cp : 0 ≤ C) (m k : ℕ) : 0 ≤ ladder C m k := by
  unfold ladder
  positivity

theorem ladder_next (C : ℝ) (m k : ℕ) :
    ladder C m (k+1) = ((m:ℝ)+1) * C * ladder C (m+1) k := by
  have asc := Nat.ascFactorial_mul_ascFactorial (m+1) 1 k
  rw [Nat.add_comm 1 k] at asc
  simp only [ladder,← asc,Nat.ascFactorial_succ,Nat.ascFactorial_zero,mul_one,Nat.add_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

def majorant (t : ℕ) (p : Finset Site → ℝ) : Prop :=
  ∀ A, 0 ≤ p A ∧ p A ≤ (siteLaw half).real (hit A t)

theorem expand_nn {W : Finset Site} {p : Finset Site → ℝ} {t : ℕ} (h : majorant t p)
    (k : ℕ) (A : Finset Site) : 0 ≤ expand W p k A := by
  induction k generalizing A with
  | zero => exact (h A).1
  | succ k ih => exact Finset.sum_nonneg fun _ _ => ih _

theorem insert_le {K : ℝ} (k1 : 1 ≤ K) {t : ℕ} (rank : Site → ℕ)
    (A : Finset Site) (inj : InjOn rank A) (i : Site)
    {f : Finset Site → ℝ} {C : ℝ} (cp : 0 ≤ C)
    (next : ∀ r : Site → ℕ, InjOn r (insert i A : Finset Site) →
      f (insert i A) ≤ price K t r (insert i A) * C) :
    f (insert i A) ≤ (price K t rank A * budget K * C) * step t A i := by
  obtain ⟨r,ir,le⟩ := append_price k1 t rank A inj i
  exact (next r ir).trans ((mul_le_mul_of_nonneg_right le cp).trans_eq (by ring))

theorem expand_le {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {t : ℕ} (tp : 1 ≤ t) {p : Finset Site → ℝ} (h : majorant t p)
    {W : Finset Site} {z : Site} {D : ℕ} (dp : 1 ≤ D)
    (sub : ∀ i ∈ W, latticeDist z i ≤ D)
    (k m : ℕ) (A : Finset Site) (size : A.card ≤ m)
    (rank : Site → ℕ) (inj : InjOn rank A) :
    expand W p k A ≤ price K t rank A * ladder (budget K * capacity t D) m k := by
  have bp := zero_le_one.trans (budget_one k1)
  have cp := mul_nonneg bp (capacity_nn t D)
  induction k generalizing m A rank with
  | zero =>
    rw [expand,ladder,pow_zero,Nat.ascFactorial_zero,Nat.cast_one,one_mul,mul_one]
    exact (h A).2.trans (finite_bound k1 fr tp rank A inj)
  | succ k ih =>
    let C := ladder (budget K * capacity t D) (m+1) k
    have cn : 0 ≤ C := ladder_nn cp _ _
    have bound (i : Site) (_ : i ∈ W) :=
      insert_le k1 rank A inj i (f:=expand W p k) cn
        (ih (m+1) (insert i A) ((Finset.card_insert_le i A).trans (Nat.succ_le_succ size)))
    rw [expand,ladder_next]
    apply (Finset.sum_le_sum bound).trans
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (row_total dp sub t A size)
      (mul_nonneg (mul_nonneg (price_nn k1 ..) bp) cn)).trans_eq (by unfold C;ring)

theorem factorial_bound {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {t : ℕ} (tp : 1 ≤ t) {p : Finset Site → ℝ} (h : majorant t p)
    {W : Finset Site} {z : Site} {D : ℕ} (dp : 1 ≤ D)
    (sub : ∀ i ∈ W, latticeDist z i ≤ D) (k : ℕ) :
    expand W p k ∅ ≤ (budget K * capacity t D)^k * (k.factorial:ℝ) := by
  simpa [price,ladder,Nat.one_ascFactorial] using
    expand_le k1 fr tp h dp sub k 0 ∅ le_rfl (fun _ => 0) (by simp)

#print axioms factorial_bound
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
