import KiwiLean.P6a.Rates
import KiwiLean.P6c.ScoreExact
import KiwiLean.P6c.SectorTopup

/-! P6b, two-part corrections: exact upper construction when at least
one extra vertex is present. The old core is K_{m,j}; the distinguished
extra vertex has h neighbours in the j-part and the rest are isolated. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a KiwiLean.P6c Finset Filter Topology
noncomputable section

/-- Core extension fraction, independent of all additional isolates. -/
def coreFraction (m j : ℕ) : ℝ :=
  (m.factorial : ℝ)*j.factorial/(m+j).factorial

/-- For q > 0 the manuscript uses this function at the limiting mass b.
The exact finite formula instead plugs in (j+1)/(m+j+1). -/
def U (b : ℝ) (h : ℕ) : ℝ := 1-b+b/((h : ℝ)+1)

def mass (m j : ℕ) : ℝ := ((j : ℝ)+1)/((m : ℝ)+j+1)

def degrees (m j h : ℕ) (i : Fin (m+1)) : ℕ := if i=0 then h else j

private def tailProd (m j : ℕ) : ℕ := ∏ i : Fin m, (i.val+1+1+j)

private theorem tail_identity (m j : ℕ) :
    tailProd m j * (j+1).factorial = (m+j+1).factorial := by
  induction m with
  | zero => simp [tailProd]
  | succ m ih =>
    unfold tailProd at *
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [mul_right_comm _ _ (j+1).factorial,ih,
      show m.succ+j+1 = m+j+1+1 by omega,Nat.factorial_succ (m+j+1)]
    rw [show m+1+1+j = m+j+1+1 by omega,mul_comm]

private theorem prefix_full {m j h : ℕ} (hh : h ≤ j)
    (σ : Equiv.Perm (Fin (m+1))) (i : Fin m) :
    ((Iic i.succ).image σ).sup (degrees m j h) = j := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    unfold degrees
    split <;> omega
  · have take (u : Fin (m+1)) (hu : u ≤ i.succ) (hz : σ u ≠ 0) :
        j ≤ ((Iic i.succ).image σ).sup (degrees m j h) := by
      have hin : σ u ∈ (Iic i.succ).image σ :=
        mem_image.mpr ⟨u,mem_Iic.mpr hu,rfl⟩
      simpa only [degrees,ite_eq_right hz] using
        (Finset.le_sup (f := degrees m j h) hin)
    by_cases hz : σ 0 = 0
    · exact take i.succ le_rfl (fun e ↦ Fin.succ_ne_zero i (σ.injective (e.trans hz.symm)))
    · exact take 0 (Fin.zero_le _) hz

private theorem sector_product {m j h : ℕ} (hh : h ≤ j)
    (σ : Equiv.Perm (Fin (m+1))) :
    (Local.sizes (degrees m j h) [] (List.ofFn σ)).prod =
      (1+degrees m j h (σ 0)) * tailProd m j := by
  rw [Global.sizes_as_product,Fin.prod_univ_succ]
  have hzero : Iic (0 : Fin (m+1)) = {0} := by
    ext x
    rw [mem_Iic,mem_singleton]
    exact ⟨fun h ↦ le_antisymm h (Fin.zero_le _),fun h ↦ h.le⟩
  simp only [List.length_nil,List.toFinset_nil,empty_union,zero_add,Fin.val_zero,
    hzero,image_singleton,sup_singleton,Fin.val_succ,prefix_full hh σ,tailProd]

private theorem sum_heads {m : ℕ} (f : Fin (m+1) → ℝ) :
    (∑ σ : Equiv.Perm (Fin (m+1)), f (σ 0)) =
      (m.factorial : ℝ) * ∑ i, f i := by
  let e : (Fin (m+1) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (m+1)) :=
    Equiv.Perm.decomposeFin.symm
  rw [← e.sum_comp (fun σ ↦ f (σ 0)),Fintype.sum_prod_type]
  simp only [e,Equiv.Perm.decomposeFin_symm_apply_zero,sum_const,card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]

private theorem W_reindex {r s : ℕ} (d : Fin r → ℕ) (hr : Fintype.card (Fin r) = s) :
    Local.W d = ∑ σ : Fin s ≃ Fin r, ((Local.sizes d [] (List.ofFn σ)).prod : ℝ)⁻¹ := by
  subst s
  rfl

/-- Exactly one exceptional sector type: the exceptional degree appears
first. Every later prefix has already met a full-degree center. -/
theorem one_exception_W (m : ℕ) {j h : ℕ} (hh : h ≤ j) :
    Local.W (degrees m j h) = coreFraction m j * U (mass m j) h := by
  let f (i : Fin (m+1)) : ℝ := (((1+degrees m j h i)*tailProd m j : ℕ) : ℝ)⁻¹
  have hw : Local.W (degrees m j h) = ∑ σ : Equiv.Perm (Fin (m+1)), f (σ 0) := by
    rw [W_reindex _ (Fintype.card_fin (m+1))]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [sector_product hh σ]
  have htail : (tailProd m j : ℝ) =
      ((m : ℝ)+j+1) * (m+j).factorial / (((j : ℝ)+1)*j.factorial) := by
    apply (eq_div_iff (by positivity)).mpr
    have H := tail_identity m j
    rw [Nat.factorial_succ j,Nat.factorial_succ (m+j)] at H
    exact_mod_cast H
  rw [hw,sum_heads,Fin.sum_univ_succ]
  simp only [f,degrees,ite_true,ite_eq_right (Fin.succ_ne_zero _),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,htail,coreFraction,U,mass]
  field_simp
  ring

/-- q counts the *other* isolates: the manuscript's q is q+1.
The poset and count are genuine P6a data, not just a scalar model. -/
theorem upper_constructor (m q : ℕ) {j h : ℕ} (hh : h ≤ j) :
    ∃ e : ℕ, Realizes (m+j+(q+1)) (m*j+h) e ∧
      (e : ℝ)/(m+j+(q+1)).factorial = coreFraction m j * U (mass m j) h := by
  classical
  let d := degrees m j h
  let N := canonicalNeighbors (j+q) d
  let V := Fin (j+q) ⊕ Fin (m+1)
  let _ : PartialOrder V := layerOrder N
  have hd (i : Fin (m+1)) : d i ≤ j+q := by
    unfold d degrees
    split <;> omega
  have hc : Fintype.card V = m+j+(q+1) := by
    unfold V
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hcmp : comparisons V = m*j+h := by
    have hc' : comparisons V = comparisonCount V := by
      rw [comparisonCount,Fintype.card_subtype,comparisons]
    rw [hc']
    refine (canonicalNeighbors_exact_comparisons (j+q) d hd).trans ?_
    rw [Fin.sum_univ_succ]
    simp [d,degrees,add_comm]
  refine ⟨layerExtensionCount N,⟨V,inferInstance,inferInstance,layerOrder N,hc,hcmp,rfl⟩,?_⟩
  have hf := canonical_fraction_eq_W d hd
  rw [Fintype.card_fin,show m+1+(j+q)=m+j+(q+1) by omega] at hf
  exact hf.trans (one_exception_W m hh)

theorem upper_candidate (m q : ℕ) {j h : ℕ} (hh : h ≤ j) {p : ℝ}
    (hd : (1-p)*((m+j+(q+1)).choose 2 : ℝ) ≤ ((m*j+h : ℕ) : ℝ)) :
    coreFraction m j * U (mass m j) h ≤
      (fPlus (m+j+(q+1)) (1-p) : ℝ)/(m+j+(q+1)).factorial := by
  obtain ⟨e,he,hf⟩ := upper_constructor m q hh
  have hmax : e ≤ fPlus (m+j+(q+1)) (1-p) :=
    le_csSup (bounded_extensions _ _) ⟨_,he,hd⟩
  rw [← hf]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmax) (by positivity)

theorem U_lipschitz (h : ℕ) (x y : ℝ) : |U x h-U y h| ≤ |x-y| := by
  have he : U x h-U y h = (y-x)*((h : ℝ)/(h+1)) := by
    unfold U
    field_simp
    ring
  rw [he,abs_mul,abs_sub_comm y x,abs_of_nonneg (show (0:ℝ) ≤ (h : ℝ)/(h+1) by positivity)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))

/-- The error is uniform in h, including a growing number of edges. -/
theorem U_moving {m j : ℕ → ℕ} {b : ℝ}
    (hb : Tendsto (fun n ↦ mass (m n) (j n)) atTop (𝓝 b)) (h : ℕ → ℕ) :
    Tendsto (fun n ↦ U (mass (m n) (j n)) (h n) - U b (h n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hb ε hε] with n hn
  rw [Real.dist_eq,sub_zero]
  rw [Real.dist_eq] at hn
  exact (U_lipschitz (h n) _ b).trans_lt hn

#print axioms one_exception_W
#print axioms upper_constructor
#print axioms upper_candidate
#print axioms U_moving
end
end KiwiLean.P6b.TwoPart
