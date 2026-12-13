import KiwiLean.P6b.CompleteSharp
import KiwiLean.P6b.FloorParts

/-! A concrete complete multipartite sequence witnessing sharpness at
every interior density. Large classes have floor(n a) points each. -/
namespace KiwiLean.P6b.Deletion.Witness
open KiwiLean.P6a KiwiLean.P6b.FloorParts Filter Finset
open scoped Classical Topology
noncomputable section

abbrev Vert (t : ℕ) (a : ℝ) (n : ℕ) := Σ i, Fin (parts t n a i)

def color (t : ℕ) (a : ℝ) (n : ℕ) : Vert t a n → Fin (t+1) := Sigma.fst

def graph (t : ℕ) (a : ℝ) (n : ℕ) : SimpleGraph (Vert t a n) :=
  (⊤ : SimpleGraph (Fin (t+1))).comap (color t a n)

theorem graph_adj (t : ℕ) (a : ℝ) (n : ℕ) (x y : Vert t a n) :
    (graph t a n).Adj x y ↔ color t a n x ≠ color t a n y := Iff.rfl

theorem color_card (t : ℕ) (a : ℝ) (n : ℕ) (i : Fin (t+1)) :
    (colorPart (color t a n) i).card = parts t n a i := by
  let f := fun j : Fin (parts t n a i) ↦ (⟨i,j⟩ : Vert t a n)
  have hi : Function.Injective f := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have he : colorPart (color t a n) i = univ.image f := by
    ext ⟨k,j⟩
    simp only [colorPart,mem_filter,mem_image]
    constructor
    · rintro ⟨_,hk⟩
      change k = i at hk
      subst k
      exact ⟨j,mem_univ _,rfl⟩
    · rintro ⟨l,_,hl⟩
      exact ⟨mem_univ _,(congrArg Sigma.fst hl).symm⟩
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

variable {t : ℕ} {a b p : ℝ}

theorem order (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : (t:ℝ)*a+b = 1) (n : ℕ) :
    Fintype.card (Vert t a n) = n := by
  simpa only [Vert,Fintype.card_sigma,Fintype.card_fin] using parts_sum (fits n ha hb hm)

theorem shape {n : ℕ} (hs : 0 < small t n a) (hl : small t n a < big n a) :
    EqualLarge (color t a n) := by
  refine ⟨Fin.last t,big n a,small t n a,hs,hl,?_⟩
  intro i
  rw [color_card]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [parts]
  · simp [parts]

theorem density_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : (t:ℝ)*a+b = 1)
    {n : ℕ} (hn : 0 < n) :
    density (graph t a n) = (collision t n a:ℝ) / (n:ℝ)^2 := by
  let _ : Nonempty (Vert t a n) := Fintype.card_pos_iff.mp (by rw [order ha hb hm]; exact hn)
  have hp (i : Fin (t+1)) : partMass (color t a n) i = (parts t n a i:ℝ) / n := by
    change ((colorPart (color t a n) i).card:ℝ) / Fintype.card (Vert t a n) = _
    rw [color_card,order ha hb hm]
  rw [← complete_density _ _ (graph_adj t a n)]
  simp only [hp,div_pow]
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_pow,← Nat.cast_sum,parts_sq]

theorem rounding_limit (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ error n a / (n:ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ ↦ (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun n ↦ div_nonneg (error_bounds n ha).1 (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right (error_bounds n ha).2.le (Nat.cast_nonneg _)) hi

theorem density_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : (t:ℝ)*a+b = 1)
    (hq : (t:ℝ)*a^2+b^2 = p) :
    Tendsto (fun n ↦ density (graph t a n)) atTop (𝓝 p) := by
  have he := rounding_limit ha
  have hl := ((tendsto_const_nhds (x := p)).sub
    (he.const_mul (2*(t:ℝ)*(a-b)))).add ((he.pow 2).const_mul ((t:ℝ)*((t:ℝ)+1)))
  rw [mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [density_eq ha hb hm hn,collision_exact n ha hb hm hq]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp

/-- The order equals n exactly, the graph density approaches p from
below, and the volume-to-prefactor ratio tends to one. -/
theorem sharp_witness {H : ℝ → ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    let a := largeMass t p
    (∀ n, Fintype.card (Vert t a n) = n) ∧
    (∀ᶠ n in atTop, EqualLarge (color t a n) ∧ density (graph t a n) ≤ p) ∧
    Tendsto (fun n ↦ density (graph t a n)) atTop (𝓝 p) ∧
    Tendsto (fun n ↦ gridVolume (graph t a n) / graphB t H (graph t a n)) atTop (𝓝 1) := by
  intro a
  obtain ⟨hb,hba,_,hm,hq⟩ := mass_equations ht hl hu
  have ha := hb.trans hba
  have hc : ∀ n, Fintype.card (Vert t a n) = n := order ha.le hb.le hm
  have hd : Tendsto (fun n ↦ density (graph t a n)) atTop (𝓝 p) :=
    density_limit ha.le hb.le hm hq
  have hev : ∀ᶠ n in atTop, EqualLarge (color t a n) ∧ density (graph t a n) ≤ p := by
    filter_upwards [eventual_fixed ht hb hba hm hq,eventually_gt_atTop 0] with n hfix hn
    refine ⟨shape hfix.1 hfix.2.1,?_⟩
    rw [density_eq ha.le hb.le hm hn,div_le_iff₀ (by positivity)]
    exact hfix.2.2.1
  refine ⟨hc,hev,hd,complete_sharp h ht (Fintype.card_fin _) hl hu (graph t a) (color t a)
    ?_ hd (Eventually.of_forall (graph_adj t a)) (hev.mono fun _ h' ↦ h'.1)⟩
  simp only [hc]
  exact tendsto_natCast_atTop_atTop

#print axioms sharp_witness
end
end KiwiLean.P6b.Deletion.Witness
