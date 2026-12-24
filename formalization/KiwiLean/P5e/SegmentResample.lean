import KiwiLean.P5e.WienerMesh
import Mathlib.Tactic.Choose

/-! Transfer from arbitrary adaptive segment meshes to the equally
spaced test. Mesh size here is actual horizontal length, not a fraction
of the full segment. The tolerance controls both coordinate errors. -/
namespace KiwiLean.P5e
open Filter MeasureTheory Real
noncomputable section

def Adaptive (X : ℝ → Plane) (p d : Plane) (δ : ℝ) : Prop :=
  ∃ (l : ℕ) (u t : ℕ → ℝ), u 0 = 0 ∧ u l = 1 ∧
    (∀ i < l, u i ≤ u (i+1) ∧ (u (i+1)-u i)*d.1 ≤ δ ∧ t i < t (i+1)) ∧
    ∀ i ≤ l, 0 ≤ t i ∧ t i ≤ 1 ∧
      |(X (t i)).1 - (p.1 + u i*d.1)| ≤ δ ∧ |(X (t i)).2 - (p.2 + u i*d.2)| ≤ δ

theorem finite_strict {l : ℕ} {t : ℕ → ℝ} (ht : ∀ i < l, t i < t (i+1))
    {i j : ℕ} (hi : i < j) (hj : j ≤ l) : t i < t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
    · exact ht _ (Nat.lt_of_succ_le hj)
    exact (ih h (by omega)).trans (ht _ (Nat.lt_of_succ_le hj))

theorem first_at {l : ℕ} {u : ℕ → ℝ} {D δ : ℝ}
    (hu : u 0 = 0) (hl : u l = 1) (hg : ∀ i < l, (u (i+1)-u i)*D ≤ δ)
    (hd : 0 < D) (hδ : 0 ≤ δ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ i ≤ l, v ≤ u i ∧ (u i-v)*D ≤ δ ∧ ∀ j < i, u j < v := by
  classical
  have he : ∃ i, v ≤ u i := ⟨l,hv'.trans_eq hl.symm⟩
  let i := Nat.find he
  have hi : i ≤ l := Nat.find_min' he (by rw [hl]; exact hv')
  have hf : ∀ j < i, u j < v := fun _ h ↦ not_le.mp (Nat.find_min he h)
  refine ⟨i,hi,Nat.find_spec he,?_,hf⟩
  cases h : i with
  | zero =>
    rw [hu]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le).trans hδ
  | succ j =>
    have hp := hf j (by omega)
    linarith only [hg j (by omega),mul_le_mul_of_nonneg_right hp.le hd.le]

variable {m : ℕ} {X : ℝ → Plane} {p d : Plane}

def tolerance (m : ℕ) : ℝ := 1/(m:ℝ)^10

theorem tolerance_pos (hm : 0 < m) : 0 < tolerance m := by unfold tolerance; positivity

theorem tolerance_small (hm : 10 ≤ m) :
    tolerance m + (m:ℝ)^2*tolerance m ≤ 1/(m:ℝ)^7 := by
  have hp : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hu : 1 ≤ (m:ℝ) := by linarith
  unfold tolerance
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (m:ℝ)),
    one_le_pow₀ hu (n := 2)]

theorem adaptive_pixel {x p d u v : ℝ} (hm : 10 ≤ m)
    (hx : |x-(p+u*d)| ≤ tolerance m) (hd : |d| ≤ (m:ℝ))
    (hu : v ≤ u) (hv : u-v ≤ (m:ℝ)*tolerance m) :
    |x-(p+v*d)| ≤ 1/(m:ℝ)^7 := by
  have he : |(u-v)*d| ≤ (m:ℝ)^2*tolerance m := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_mul hv hd (abs_nonneg _) (by
      have hh := tolerance_pos (show 0 < m by omega)
      positivity)).trans_eq (by ring)
  rw [show x-(p+v*d) = x-(p+u*d)+(u-v)*d by ring]
  exact (abs_add_le _ _).trans ((add_le_add hx he).trans (tolerance_small hm))

theorem Adaptive.resample (hm : 10 ≤ m) (hb : InBox m p d)
    (ha : Adaptive X p d (tolerance m)) : Approx X p d (m^4) (1/(m:ℝ)^7) := by
  obtain ⟨l,u,t,hu,hl,hg,hw⟩ := ha
  have hp : 0 < m := by omega
  have hd : 0 < d.1 := (by positivity : 0 < 1/(m:ℝ)).trans_le hb.2.2.2.2
  let v (j : ℕ) := (j:ℝ)/((m^4:ℕ):ℝ)
  have he (j : ℕ) (hj : j ≤ m^4) : ∃ i ≤ l, v j ≤ u i ∧
      (u i-v j)*d.1 ≤ tolerance m ∧ ∀ b < i, u b < v j :=
    first_at hu hl (fun i hi ↦ (hg i hi).2.1) hd (tolerance_pos hp).le
      (by unfold v; positivity) (div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity))
  choose! I hI hU hD hMin using he
  have hdiff (j : ℕ) (hj : j ≤ m^4) :
      u (I j) - v j ≤ (m:ℝ)*tolerance m := by
    have hh := (mul_le_mul_of_nonneg_left hb.2.2.2.2 (sub_nonneg.mpr (hU j hj))).trans (hD j hj)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at hh
    exact hh
  refine ⟨t ∘ I,fun j hj ↦ (hw _ (hI j hj)).1,?_,(hw _ (hI _ le_rfl)).2.1,?_⟩
  · intro j hj
    have hgap : u (I j) < v (j+1) := by
      have hh : (m:ℝ)*tolerance m < 1/((m^4:ℕ):ℝ) := by
        have hp' : (10:ℝ) ≤ m := by exact_mod_cast hm
        rw [Nat.cast_pow,tolerance]
        field_simp
        have hl' : 1 < (m:ℝ) := by linarith
        exact one_lt_pow₀ hl' (by decide)
      have hd' : v (j+1) = v j + 1/((m^4:ℕ):ℝ) := by simp [v,add_div]
      rw [hd']
      linarith only [hdiff j hj.le,hh]
    have hi : I j < I (j+1) := by
      rcases lt_trichotomy (I j) (I (j+1)) with hh | hh | hh
      · exact hh
      · rw [hh] at hgap
        exact False.elim (hgap.not_ge (hU (j+1) (Nat.succ_le_of_lt hj)))
      · have hv : v j ≤ v (j+1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
        exact False.elim ((hMin j hj.le _ hh).not_ge (hv.trans (hU (j+1) (Nat.succ_le_of_lt hj))))
    exact finite_strict (fun i hi ↦ (hg i hi).2.2) hi (hI (j+1) (Nat.succ_le_of_lt hj))
  · intro j hj
    obtain ⟨_,_,hx,hy⟩ := hw _ (hI j hj)
    exact ⟨adaptive_pixel hm hx hb.2.2.1 (hU j hj) (hdiff j hj),
      adaptive_pixel hm hy hb.2.2.2.1 (hU j hj) (hdiff j hj)⟩

#print axioms Adaptive.resample
end
end KiwiLean.P5e