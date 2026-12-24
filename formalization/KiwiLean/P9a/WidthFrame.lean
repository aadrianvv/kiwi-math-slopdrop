import KiwiLean.P9a.LatticePoly

/-! A maximum determinant frame, with its inscribed coordinate box. -/
namespace KiwiLean.P9a.Geometry
open Set Module
noncomputable section

variable {d : ℕ}

theorem maximal_frame {F : Set (RVec d)} (hf : F.Finite)
    {r : ℝ} (hr : 0 < r) (he : ∀ i, r • Pi.basisFun ℝ (Fin d) i ∈ F) :
    ∃ b : Basis (Fin d) ℝ (RVec d), (∀ i, b i ∈ F) ∧
      ∀ x ∈ F, ∀ i, |b.equivFun x i| ≤ 1 := by
  classical
  let e := Pi.basisFun ℝ (Fin d)
  let U := {v : Fin d → RVec d | ∀ i, v i ∈ F}
  have hu : U.Finite := Set.Finite.pi' (t := fun _ : Fin d ↦ F) (fun _ ↦ hf)
  let w := fun i ↦ r • e i
  have hw : w ∈ hu.toFinset := hu.mem_toFinset.mpr he
  obtain ⟨v, hv, hmax⟩ := hu.toFinset.exists_max_image (fun v ↦ |e.det v|) ⟨w, hw⟩
  have hvf : ∀ i, v i ∈ F := hu.mem_toFinset.mp hv
  have hpos : 0 < |e.det v| := by
    refine lt_of_lt_of_le ?_ (hmax w hw)
    change 0 < |e.det w|
    have hw' : e.det w = r ^ d := by
      rw [show e = Pi.basisFun ℝ (Fin d) from rfl, Pi.basisFun_det_apply]
      change (r • Matrix.of e).det = r ^ d
      rw [Matrix.det_smul, Fintype.card_fin, ← Pi.basisFun_det_apply,
        show Pi.basisFun ℝ (Fin d) = e from rfl, Basis.det_self, mul_one]
    rw [hw', abs_of_pos (by positivity)]
    positivity
  have hi : LinearIndependent ℝ v := by
    apply Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of v)
    rw [← Pi.basisFun_det_apply]
    exact abs_pos.mp hpos
  have hs : ⊤ ≤ Submodule.span ℝ (range v) :=
    (hi.span_eq_top_of_card_eq_finrank' (Module.finrank_pi ℝ).symm).ge
  let b := Basis.mk hi hs
  refine ⟨b, ?_, ?_⟩
  · simpa only [b, Basis.coe_mk] using hvf
  intro x hx i
  have hwx : Function.update v i x ∈ hu.toFinset := by
    apply hu.mem_toFinset.mpr
    intro j
    by_cases h : j = i
    · simpa [h] using hx
    simpa [h] using hvf j
  have heq := congrArg (fun l : RVec d →ₗ[ℝ] ℝ ↦ l x)
    (e.det_smul_mk_coord_eq_det_update hi hs i)
  change e.det v * b.equivFun x i = e.det (Function.update v i x) at heq
  have hm : |e.det (Function.update v i x)| ≤ |e.det v| := hmax _ hwx
  rw [← heq, abs_mul] at hm
  exact (mul_le_mul_iff_right₀ hpos).mp (by rwa [mul_one])

theorem cube_mem {K : Set (RVec d)} (hd : 0 < d) (hc : Convex ℝ K) (h0 : 0 ∈ K)
    (b : Basis (Fin d) ℝ (RVec d)) (hb : ∀ i, b i ∈ K)
    (x : RVec d) (hx : ∀ i, b.equivFun x i ∈ Icc 0 (1 / (d : ℝ))) : x ∈ K := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let w := fun i ↦ (d : ℝ) * b.equivFun x i
  have hm (i) : w i • b i ∈ K := by
    apply hc.smul_mem_of_zero_mem h0 (hb i)
    exact ⟨mul_nonneg hd'.le (hx i).1, by
      unfold w
      rw [mul_comm]
      exact (le_div_iff₀ hd').mp (hx i).2⟩
  have hw : (∑ _ : Fin d, (d : ℝ)⁻¹) = 1 := by
    simp [hd'.ne']
  have hh := hc.sum_mem (fun _ _ ↦ inv_nonneg.mpr hd'.le) hw (fun i _ ↦ hm i)
  simpa only [w, smul_smul, inv_mul_cancel_left₀ hd'.ne', b.sum_equivFun] using hh

#print axioms maximal_frame
#print axioms cube_mem
end
end KiwiLean.P9a.Geometry
