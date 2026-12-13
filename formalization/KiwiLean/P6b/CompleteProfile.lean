import KiwiLean.P6b.CompleteVolume
import KiwiLean.P6b.DeletionProfile
import KiwiLean.P6b.BranchStability
import KiwiLean.P6b.EntropyPrefactor

/-! Exact identification of the Stirling model at the graph's own
density for one smaller class and all remaining classes equal. -/
namespace KiwiLean.P6b.Deletion
open KiwiLean.P6a Finset Real
open scoped Classical
noncomputable section

variable {t : ℕ} {p a b : ℝ}

/-- The two equations uniquely identify the ordered masses. -/
theorem identify_branch (ht : 1 ≤ t) (hb : 0 < b) (hba : b < a)
    (hs : (t:ℝ)*a+b = 1) (hq : (t:ℝ)*a^2+b^2 = p) :
    1/((t:ℝ)+1) < p ∧ p < 1/(t:ℝ) ∧ largeMass t p = a ∧ smallMass t p = b := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hgap : ((t:ℝ)+1)*p-1 = (t:ℝ)*(a-b)^2 := by
    calc
      _ = ((t:ℝ)+1)*((t:ℝ)*a^2+b^2)-((t:ℝ)*a+b)^2 := by rw [hq,hs]; ring
      _ = _ := by ring
  have hlo : 1/((t:ℝ)+1) < p := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hgap,mul_pos ht' (pow_pos (sub_pos.mpr hba) 2)]
  have hhi : p < 1/(t:ℝ) := by
    apply (lt_div_iff₀ ht').mpr
    have hh : ((t:ℝ)+1)*b < 1 := by linarith only [hs,mul_lt_mul_of_pos_left hba ht']
    have hk : 1-(t:ℝ)*p = b*(2-((t:ℝ)+1)*b) := by
      rw [← hq]
      linear_combination -((t:ℝ)*a+1-b)*hs
    linarith only [hk,mul_pos hb (show 0 < 2-((t:ℝ)+1)*b by linarith)]
  have hg : massGap t p = a-b := by
    rw [massGap,hgap,mul_div_cancel_left₀ _ ht'.ne',Real.sqrt_sq (sub_nonneg.mpr hba.le)]
  have ha : largeMass t p = a := by
    rw [largeMass,hg,div_eq_iff (by positivity)]
    linarith only [hs]
  refine ⟨hlo,hhi,ha,?_⟩
  rw [smallMass,ha]
  linarith only [hs]

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem profile_sum (i₀ : I) (hI : Fintype.card I = t+1)
    (x : I → ℝ) (hx : ∀ i, x i = if i=i₀ then b else a) (f : ℝ → ℝ) :
    ∑ i, f (x i) = (t:ℝ)*f a + f b := by
  have he : ∑ i ∈ univ.erase i₀, f (x i) = ∑ _i ∈ univ.erase i₀, f a := by
    exact sum_congr rfl fun i hi ↦ by rw [hx,ite_eq_right (mem_erase.mp hi).1]
  rw [← sum_erase_add _ _ (mem_univ i₀),he,sum_const,card_erase_of_mem (mem_univ i₀),
    card_univ,hI,hx]
  simp

private theorem profile_prod (i₀ : I) (hI : Fintype.card I = t+1)
    (x : I → ℝ) (hx : ∀ i, x i = if i=i₀ then b else a) (ha : 0 < a) :
    (∏ i, Real.sqrt (x i)) = Real.sqrt (a^t * b) := by
  have he : ∏ i ∈ univ.erase i₀, Real.sqrt (x i) = ∏ _i ∈ univ.erase i₀, Real.sqrt a := by
    exact prod_congr rfl fun i hi ↦ by rw [hx,ite_eq_right (mem_erase.mp hi).1]
  rw [← prod_erase_mul _ _ (mem_univ i₀),he,prod_const,card_erase_of_mem (mem_univ i₀),
    card_univ,hI,hx,ite_eq_left rfl,Nat.add_sub_cancel]
  rw [Real.sqrt_mul (pow_nonneg ha.le _),Real.sqrt_eq_rpow (a^t),Real.sqrt_eq_rpow a,
    ← Real.rpow_natCast_mul ha.le,← Real.rpow_mul_natCast ha.le,mul_comm (t:ℝ)]

private theorem profile_scale (n : ℕ) (t : ℕ) :
    Real.sqrt (2*(n:ℝ)*Real.pi)^t =
      (2*Real.pi)^((t:ℝ)/2) * (n:ℝ)^((t:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/2*t = (t:ℝ)/2 by ring,
    show 2*(n:ℝ)*Real.pi = (2*Real.pi)*n by ring,Real.mul_rpow (by positivity) (by positivity)]

variable {V : Type} [Fintype V]

/-- Class sizes are exactly equal except for one strictly smaller nonempty
class. The index of that class can change along a sequence. -/
def EqualLarge (c : V → I) : Prop :=
  ∃ (i₀ : I) (r s : ℕ), 0 < s ∧ s < r ∧
    ∀ i, (colorPart c i).card = if i = i₀ then s else r

variable [Nonempty V]

omit [DecidableEq I] in
theorem complete_density (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (hG : ∀ x y, G.Adj x y ↔ c x ≠ c y) :
    ∑ i, (partMass c i)^2 = density G := by
  have he : mismatch G.Adj (fun x y ↦ c x ≠ c y) = 0 := by
    simp [mismatch,differences,hG]
  have h := partMass_density (G := G) (ε := 0) c (by rw [he]; simp)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- The polynomial factor as well as the entropy term agree exactly.
There is no loss from replacing the limiting density by the moving one. -/
theorem own_density {H : ℝ → ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hI : Fintype.card I = t+1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (hG : ∀ x y, G.Adj x y ↔ c x ≠ c y) (he : EqualLarge c) :
    (∀ i, smallMass t (density G) ≤ partMass c i) ∧
    (∀ i, 0 < (colorPart c i).card) ∧
    massPrefactor (fun i ↦ (colorPart c i).card) (Fintype.card V) = graphB t H G := by
  obtain ⟨i₀,r,s,hs,hsr,hc⟩ := he
  let a := (r:ℝ) / Fintype.card V
  let b := (s:ℝ) / Fintype.card V
  have hb : 0 < b := by unfold b; positivity
  have hba : b < a := (div_lt_div_iff_of_pos_right (by positivity : 0 < (Fintype.card V:ℝ))).mpr
    (Nat.cast_lt.mpr hsr)
  have hm (i : I) : partMass c i = if i=i₀ then b else a := by
    change ((colorPart c i).card:ℝ) / Fintype.card V = _
    rw [hc]
    split <;> rfl
  have hm₁ : (t:ℝ)*a+b = 1 := (profile_sum i₀ hI _ hm id).symm.trans (partMass_sum c)
  have hm₂ : (t:ℝ)*a^2+b^2 = density G :=
    (profile_sum i₀ hI _ hm (· ^ 2)).symm.trans (complete_density G c hG)
  obtain ⟨hl,hu,ha',hb'⟩ := identify_branch ht hb hba hm₁ hm₂
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [hb',hm]
    split
    · exact le_rfl
    · exact hba.le
  · intro i
    rw [hc]
    split
    · exact hs
    · exact hs.trans hsr
  · have hlog : H (density G) = -(∑ i, partMass c i * Real.log (partMass c i)) := by
      rw [profile_on_branch h ht hl hu,ha',hb',profile_sum i₀ hI _ hm (fun x ↦ x * Real.log x)]
    unfold massPrefactor
    change Real.sqrt (2*(Fintype.card V:ℝ)*Real.pi)^(Fintype.card I-1) *
      (∏ i, Real.sqrt (partMass c i)) * Real.exp ((Fintype.card V:ℝ) *
      ∑ i, partMass c i * Real.log (partMass c i)) = _
    rw [hI,Nat.add_sub_cancel,profile_scale,profile_prod i₀ hI _ hm (hb.trans hba),
      graphB,normalizer,prefactor,ha',hb',hlog,neg_mul_neg]
    ring

#print axioms identify_branch
#print axioms own_density
end
end KiwiLean.P6b.Deletion
