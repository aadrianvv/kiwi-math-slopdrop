module

public import KiwiLean.P6a.Entropy

/-! Uniqueness up to permutation and stability of entropy minimizers on a
fixed finite alphabet. The collision constraint may be an upper bound. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar.Profile
open Real Set Finset

variable {h : ℝ → ℝ} {p : ℝ} {I : Type*} [Fintype I] {v z : I → ℝ}

/-- The two moments fix the number of copies of the largest mass, and
also the square of its difference from the possible remaining mass. -/
private lemma shape_params {k : ℕ} {a b : ℝ} (hp : 0 < p) (hk : 1 ≤ k)
    (hb : 0 ≤ b) (hba : b < a) (hm : k*a+b = 1) (hq : k*a^2+b^2 = p) :
    ⌊1/p⌋₊ = k ∧ k*(a-b)^2 = (k+1)*p - 1 := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have he : k*(a-b)^2 = (k+1)*p - 1 := by
    rw [← hq]
    linarith only [congrArg (fun x : ℝ => x^2) hm]
  refine ⟨(Nat.floor_eq_iff (one_div_pos.mpr hp).le).mpr ⟨?_,?_⟩,he⟩
  · rw [le_div_iff₀ hp, ← hq]
    linarith only [mul_nonneg hk'.le (mul_nonneg hb (sub_nonneg.mpr hba.le)),
      mul_nonneg hb (show 0 ≤ k*a+b by rw [hm]; exact zero_le_one),
      congrArg (fun x : ℝ => x^2) hm]
  · rw [div_lt_iff₀ hp]
    linarith only [he,mul_pos hk' (sq_pos_of_pos (sub_pos.mpr hba))]

private lemma shape_for (P : Profile h) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p) :
    ∃ (k : ℕ) (a b : ℝ), 1 ≤ k ∧ 0 ≤ b ∧ b < a ∧ k*a+b = 1 ∧ k*a^2+b^2 = p ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i, f (v i) = k * f a + f b := by
  have hmax (y : I → ℝ) (hy : ∀ i, 0 ≤ y i) (hm : ∑ i, y i = 1)
      (hq' : (∑ i, y i ^ 2) = ∑ i, v i ^ 2) :
      (∑ i, y i * log (y i)) ≤ ∑ i, v i * log (v i) := by
    have hh := P.entropy y hy hm
    rw [hq', hq, ← he] at hh
    exact neg_le_neg_iff.mp hh
  obtain ⟨k,a,b,hk,_,hb,hba,hf⟩ := Entropy.optimal_shape hv hs hmax
  exact ⟨k,a,b,hk,hb,hba,(hf id rfl).symm.trans hs,
    (hf (·^2) (by simp)).symm.trans hq,hf⟩

private lemma perm_of_sum_eq
    (he : ∀ f : ℝ → ℝ, f 0 = 0 → (∑ i, f (v i)) = ∑ i, f (z i)) :
    ∃ σ : Equiv.Perm I, ∀ i, z (σ i) = v i := by
  classical
  have hall (f : ℝ → ℝ) : (∑ i, f (v i)) = ∑ i, f (z i) := by
    have hh := he (fun x => f x - f 0) (sub_self _)
    rw [sum_sub_distrib, sum_sub_distrib] at hh
    exact sub_left_inj.mp hh
  have hcard (a : ℝ) : Fintype.card {i // v i = a} = Fintype.card {i // z i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h := hall (fun x => if x = a then 1 else 0)
    rw [sum_boole, sum_boole] at h
    exact_mod_cast h
  let e (a : ℝ) := Fintype.equivOfCardEq (hcard a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

/-- Two optimal probability vectors with the same collision probability
and alphabet agree up to a permutation. -/
theorem entropy_unique (P : Profile h) (hp : 0 < p)
    (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p)
    (hz : ∀ i, 0 ≤ z i) (hs' : ∑ i, z i = 1)
    (hq' : ∑ i, z i^2 = p) (he' : -(∑ i, z i * log (z i)) = h p) :
    ∃ σ : Equiv.Perm I, ∀ i, z (σ i) = v i := by
  obtain ⟨k,a,b,hk,hb,hba,hm,hq,hf⟩ := P.shape_for hv hs hq he
  obtain ⟨l,c,d,hl,hd,hdc,hn,hr,hg⟩ := P.shape_for hz hs' hq' he'
  obtain ⟨hk',hab⟩ := shape_params hp hk hb hba hm hq
  obtain ⟨hl',hcd⟩ := shape_params hp hl hd hdc hn hr
  have hkl := hk'.symm.trans hl'
  clear hl'
  subst l
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have habcd := (sq_eq_sq₀ (sub_nonneg.mpr hba.le) (sub_nonneg.mpr hdc.le)).mp
    (mul_left_cancel₀ hk₀.ne' (hab.trans hcd.symm))
  have hac : a = c := by
    apply mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
    linarith only [habcd,hm,hn]
  subst c
  have hbd : b = d := by linarith only [habcd]
  subst d
  exact perm_of_sum_eq fun f h0 => (hf f h0).trans (hg f h0).symm

private lemma entropy_exact (P : Profile h) (hp : 0 < p) (hp' : p < 1)
    (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p)
    (hz : ∀ i, 0 ≤ z i) (hs' : ∑ i, z i = 1)
    (hq' : ∑ i, z i^2 ≤ p) (he' : -(∑ i, z i * log (z i)) ≤ h p) :
    ∃ σ : Equiv.Perm I, ∀ i, z (σ i) = v i := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < z i := by
    by_contra! h
    have := sum_eq_zero (s := univ) (f := z) (fun i _ => le_antisymm (h i) (hz i))
    linarith
  have hpos : 0 < ∑ i, z i^2 := (sq_pos_of_pos hi).trans_le
    (single_le_sum (s := univ) (f := fun i => z i^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have hl := P.entropy z hz hs'
  have eq := hq'.eq_or_lt.resolve_right fun h =>
    (P.strictAnti ⟨hpos,hq'.trans hp'.le⟩ ⟨hp,hp'.le⟩ h).not_ge (hl.trans he')
  rw [eq] at hl
  exact P.entropy_unique hp hv hs hq he hz hs' eq (le_antisymm he' hl)

/-- Stability on a fixed finite alphabet. The tolerance is obtained from
the minimum constraint violation on a compact set avoiding the orbit
of v under permutations. -/
theorem entropy_stability (P : Profile h) (hp : 0 < p) (hp' : p < 1)
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i = 1) →
      (∑ i, z i^2) ≤ p + δ → -(∑ i, z i * log (z i)) ≤ h p + δ →
      ∃ σ : Equiv.Perm I, ∀ i, |z (σ i) - v i| ≤ ε := by
  let B := ⋂ σ : Equiv.Perm I, ⋃ i, {z : I → ℝ | ε ≤ |z (σ i) - v i|}
  have hB : IsClosed B := by
    refine isClosed_iInter fun σ => isClosed_iUnion_of_finite fun i => ?_
    exact isClosed_le continuous_const (((continuous_apply (σ i)).sub continuous_const).abs)
  let S := Icc (0 : I → ℝ) 1 ∩ {z | ∑ i, z i = 1} ∩ B
  have hS : IsCompact S :=
    (isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)).inter_right hB
  let gap (z : I → ℝ) := max ((∑ i, z i^2) - p) (-(∑ i, z i * log (z i)) - h p)
  have hc : Continuous gap := by
    exact ((continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)).sub
      continuous_const).max ((continuous_finsetSum _ (fun i _ =>
        continuous_mul_log.comp (continuous_apply i))).neg.sub continuous_const)
  have pos (z : I → ℝ) (hz : z ∈ S) : 0 < gap z := by
    by_contra! hle
    obtain ⟨ha,hb⟩ := max_le_iff.mp hle
    obtain ⟨σ,hσ⟩ := P.entropy_exact hp hp' hv hs hq he hz.1.1.1 hz.1.2
      (sub_nonpos.mp ha) (sub_nonpos.mp hb)
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hz.2 σ)
    change ε ≤ |z (σ i) - v i| at hi
    rw [hσ i,sub_self,abs_zero] at hi
    exact hε.not_ge hi
  obtain ⟨δ,hδ,hlow⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, δ < gap z := by
    by_cases hn : S.Nonempty
    · obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hn hc.continuousOn
      exact ⟨gap z/2, half_pos (pos z hz), fun _ hy => (half_lt_self (pos z hz)).trans_le (hmin hy)⟩
    · exact ⟨1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩
  refine ⟨δ,hδ,?_⟩
  intro z hz hs' hq' he'
  by_contra! hbad
  have hz' : z ≤ 1 := fun i =>
    (single_le_sum (s := univ) (f := z) (fun j _ => hz j) (mem_univ i)).trans_eq hs'
  have hzB : z ∈ B := Set.mem_iInter.mpr fun σ => by
    obtain ⟨i,hi⟩ := hbad σ
    exact Set.mem_iUnion.mpr ⟨i,hi.le⟩
  exact (hlow z ⟨⟨⟨hz,hz'⟩,hs'⟩,hzB⟩).not_ge
    (max_le (sub_le_iff_le_add'.mpr hq') (sub_le_iff_le_add'.mpr he'))

end KiwiLean.P6a.Scalar.Profile
