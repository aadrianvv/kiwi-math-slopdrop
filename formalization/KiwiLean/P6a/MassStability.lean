module

public import KiwiLean.P6a.EntropyStability
public import KiwiLean.P6a.Clip

/-! Uniform approximation of optimal masses by grouping an arbitrary
finite probability law. Both the law and the optimal vector may have zeros. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar.Profile
open Real Set Finset

variable {I : Type} [Fintype I] [Nonempty I]
  {h : ℝ → ℝ} {p ε : ℝ}

/-- Once every target mass is covered to tolerance ε / |I|, conservation
of total mass controls the excess over the target as well. -/
private lemma excess {v y : I → ℝ} (hv : ∑ i, v i = 1) (hy : ∑ i, y i = 1)
    (hε : 0 < ε) (h : ∀ i, v i ≤ y i + ε / Fintype.card I) :
    ∀ i, |y i - v i| ≤ ε := by
  let d := ε / Fintype.card I
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := div_pos hε hc
  have hsum : ∑ i, (y i + d - v i) = ε := by
    rw [sum_sub_distrib, sum_add_distrib, hy, hv, sum_const, card_univ, nsmul_eq_mul,
      show (Fintype.card I : ℝ) * d = ε from mul_div_cancel₀ _ hc.ne']
    ring
  have hdε : d ≤ ε := (div_le_self hε.le (Nat.one_le_cast.mpr Fintype.card_pos))
  intro i
  have hle : y i + d - v i ≤ ε := (single_le_sum (s := univ)
    (f := fun j => y j + d - v j) (fun j _ => sub_nonneg.mpr (h j)) (mem_univ i)).trans_eq hsum
  rw [abs_le]
  exact ⟨by linarith only [show v i ≤ y i + d from h i,hdε], by linarith only [hle,hd]⟩

variable [DecidableEq I]

/-- Pad both vectors by zeros on opposite sides of a disjoint union.
After matching coordinates, assign any leftover masses to a fixed target. -/
private theorem padded (P : Profile h) (hp : 0 < p) (hp' : p < 1)
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p)
    (hε : 0 < ε) (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (J : Type) [Fintype J] (x : J → ℝ) (c : J → Fin K),
      (∀ j, 0 ≤ x j) → (∑ j, x j = 1) →
      let z := fun l => ∑ j ∈ univ.filter (fun j => c j = l), x j
      (∑ l, z l^2) ≤ p + η → -(∑ l, z l * log (z l)) ≤ h p + η →
      ∃ b : J → I, ∀ i, |(∑ j ∈ univ.filter (fun j => b j = i), x j) - v i| ≤ ε := by
  let u : I ⊕ Fin K → ℝ := Sum.elim v (fun _ => 0)
  have hu : ∀ i, 0 ≤ u i := by rintro (i | j); exact hv i; exact le_rfl
  have hm : ∑ i, u i = 1 := by simp [u,Fintype.sum_sum_type,hs]
  have hc : ∑ i, u i^2 = p := by simp [u,Fintype.sum_sum_type,hq]
  have hh : -(∑ i, u i * log (u i)) = h p := by simp [u,Fintype.sum_sum_type,he]
  have hd : 0 < ε / Fintype.card I := div_pos hε (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨η,hη,hstable⟩ := P.entropy_stability hp hp' u hu hm hc hh hd
  refine ⟨η,hη,?_⟩
  intro J _ x c hx hsum z hq' he'
  let w : I ⊕ Fin K → ℝ := Sum.elim (fun _ => 0) z
  have hz : ∑ i, z i = 1 := (sum_fiberwise univ c x).trans hsum
  have hw : ∀ i, 0 ≤ w i := by
    rintro (i | j)
    · exact le_rfl
    · exact sum_nonneg fun l _ => hx l
  have hm' : ∑ i, w i = 1 := by simp [w,Fintype.sum_sum_type,hz]
  have hc' : (∑ i, w i^2) ≤ p + η := by simpa [w,Fintype.sum_sum_type] using hq'
  have hh' : -(∑ i, w i * log (w i)) ≤ h p + η := by simpa [w,Fintype.sum_sum_type] using he'
  obtain ⟨σ,hσ⟩ := hstable w hw hm' hc' hh'
  let r : I ⊕ Fin K → I := Sum.elim id (fun _ => Classical.arbitrary I)
  let b (j : J) := r (σ.symm (.inr (c j)))
  refine ⟨b,excess hs ((sum_fiberwise univ b x).trans hsum) hε ?_⟩
  intro i
  have hlow : w (σ (.inl i)) ≤ ∑ j ∈ univ.filter (fun j => b j = i), x j := by
    cases hval : σ (.inl i) with
    | inl l => exact sum_nonneg fun j _ => hx j
    | inr l =>
      change z l ≤ _
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hx j)
      intro j hj
      obtain ⟨hj,hcj⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,by unfold b; rw [hcj,← hval,Equiv.symm_apply_apply]; rfl⟩
  have hnear := (abs_le.mp (hσ (.inl i))).1
  change -(ε / Fintype.card I) ≤ w (σ (.inl i)) - v i at hnear
  linarith only [hnear,hlow]

/-- For sufficiently small smoothing and slack, the atoms of a probability
vector can be assigned to the prescribed optimal masses to within ε.
The constants are independent of the number of input atoms. -/
theorem mass_stability (P : Profile h) (hp : 0 < p) (hp' : p < 1)
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p)
    (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (J : Type) [Fintype J] [Nonempty J] [DecidableEq J] (x : J → ℝ),
      (∀ j, 0 ≤ x j) → (∑ j, x j = 1) → (∑ j, x j^2) ≤ p + δ →
      -(∑ j, x j * log (x j + τ)) ≤ h p + δ →
      ∃ c : J → I, ∀ i, |(∑ j ∈ univ.filter (fun j => c j = i), x j) - v i| ≤ ε := by
  obtain ⟨K,_,hclip⟩ := P.clip (show p ∈ Ioo (0:ℝ) 1 from ⟨hp,hp'⟩)
  obtain ⟨η,hη,hstable⟩ := P.padded hp hp' v hv hs hq he hε K
  obtain ⟨τ,hτ,δ,hδ,ht⟩ := hclip η hη
  refine ⟨τ,hτ,δ,hδ,?_⟩
  intro J _ _ _ x hx hsum hcol hent
  obtain ⟨c,hc⟩ := ht J x hx hsum hcol hent
  exact hstable J x c hx hsum hc.1 hc.2

end KiwiLean.P6a.Scalar.Profile
