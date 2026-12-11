import KiwiLean.FeigenbaumLimit.Wave11FStructure
import KiwiLean.FeigenbaumLimit.Wave11FRootCounts

namespace KiwiLean.Wave11F
open Matrix KiwiLean.Feigenbaum
open scoped Matrix
noncomputable section

def endpoint (n : ℕ) : Vert n := ⟨2^n,by omega⟩
def midpoint (n : ℕ) : Vert (n+1) := ⟨2^n,by rw [pow_succ]; omega⟩

theorem interior_compl_card (n : ℕ) : Fintype.card {i // ¬innerVert n i}=2 := by
  classical
  rw [Fintype.card_subtype]
  have E : (Finset.univ : Finset (Vert n)).filter (fun i => ¬innerVert n i) = {0,endpoint n} := by
    apply Finset.ext
    intro x
    have H := x.isLt
    rw [Finset.mem_filter_univ]
    simp only [Finset.mem_insert,Finset.mem_singleton,
      innerVert,Fin.ext_iff,endpoint,Fin.val_zero]
    omega
  rw [E,Finset.card_pair]
  intro HE
  have H := congrArg Fin.val HE
  have Hn : 0<2^n := by positivity
  change 0=2^n at H
  omega

theorem core_compl_card (n : ℕ) : Fintype.card {i // ¬coreVert n i}=3 := by
  classical
  rw [Fintype.card_subtype]
  have E : (Finset.univ : Finset (Vert (n+1))).filter (fun i => ¬coreVert n i) =
      {0,midpoint n,endpoint (n+1)} := by
    apply Finset.ext
    intro x
    have H := x.isLt
    rw [Finset.mem_filter_univ]
    simp only [Finset.mem_insert,Finset.mem_singleton,
      coreVert,Fin.ext_iff,endpoint,midpoint,Fin.val_zero]
    omega
  rw [E,Finset.card_insert_of_notMem,Finset.card_pair]
  · have H : 0<2^n := by positivity
    intro he
    have E := congrArg Fin.val he
    change 2^n=2^(n+1) at E
    rw [pow_succ] at E
    omega
  · have H : 0<2^n := by positivity
    simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,endpoint,midpoint,Fin.val_zero,pow_succ]
    omega

theorem count_doubling_step (n : ℕ) (t : ℝ) :
    eigCount (adjacencyReal (n+1)) t ≤ 2*eigCount (adjacencyReal n) t+3 ∧
    2*eigCount (adjacencyReal n) t ≤ eigCount (adjacencyReal (n+1)) t+4 := by
  have h₀ := eigCount_principal (adjacency_hermitian n) (innerVert n) t
  have h₁ := eigCount_principal (adjacency_hermitian (n+1)) (coreVert n) t
  change eigCount (interiorMatrix n) t≤eigCount (adjacencyReal n) t ∧
    eigCount (adjacencyReal n) t≤eigCount (interiorMatrix n) t+Fintype.card {i // ¬innerVert n i} at h₀
  change eigCount (coreMatrix n) t≤eigCount (adjacencyReal (n+1)) t ∧
    eigCount (adjacencyReal (n+1)) t≤eigCount (coreMatrix n) t+Fintype.card {i // ¬coreVert n i} at h₁
  rw [interior_compl_card] at h₀
  rw [core_compl_card] at h₁
  have H := eigCount_reindex (coreMatrix n) (coreEquiv n) t
  rw [core_eq_blocks,eigCount_blocks] at H
  omega

def cdf (n : ℕ) (t : ℝ) : ℝ := eigCount (adjacencyReal n) t/((2:ℝ)^n+1)

theorem cdf_step (n : ℕ) (t : ℝ) : |cdf (n+1) t-cdf n t|≤5/((2:ℝ)^(n+1)+1) := by
  obtain ⟨H₁,H₂⟩ := count_doubling_step n t
  have H₃ : eigCount (adjacencyReal n) t≤2^n+1 := by
    rw [eigCount_eq_low (adjacency_hermitian n)]
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have Hd : 0<(2:ℝ)^n+1 := by positivity
  have HD : 0<(2:ℝ)^(n+1)+1 := by positivity
  have h₁ : (eigCount (adjacencyReal (n+1)) t:ℝ)≤2*eigCount (adjacencyReal n) t+3 := by exact_mod_cast H₁
  have h₂ : (2:ℝ)*eigCount (adjacencyReal n) t≤eigCount (adjacencyReal (n+1)) t+4 := by exact_mod_cast H₂
  have h₃ : (eigCount (adjacencyReal n) t:ℝ)≤(2:ℝ)^n+1 := by exact_mod_cast H₃
  have hpos : 0≤(eigCount (adjacencyReal n) t:ℝ) := by positivity
  unfold cdf
  apply abs_le.mpr
  have HE := congrArg (fun z : ℝ => z*(eigCount (adjacencyReal n) t:ℝ))
    (show (2:ℝ)^(n+1)+1=2*((2:ℝ)^n+1)-1 by rw [pow_succ]; ring)
  constructor <;> field_simp <;>
    nlinarith [HE,mul_nonneg Hd.le hpos, mul_le_mul_of_nonneg_right h₁ Hd.le,
      mul_le_mul_of_nonneg_right h₂ Hd.le]
#print axioms count_doubling_step
#print axioms cdf_step
end
end KiwiLean.Wave11F
