module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPrefixChart
public import KiwiLean.SpeyerP2aFullSupport.SpeyerConeReplay

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical
variable {n : ℕ} {R K : Type*} [AddCommGroup K]

def rootVector [One K] (i j : Fin (n+1)) : ZeroSumVec n K :=
  ⟨Pi.single (M:=fun _ : Fin (n+1) => K) j (1 : K) - Pi.single (M:=fun _ : Fin (n+1) => K) i 1, by
    change ∑ k, (Pi.single (M:=fun _ : Fin (n+1) => K) j (1 : K) k - Pi.single (M:=fun _ : Fin (n+1) => K) i (1 : K) k) = 0
    rw [Finset.sum_sub_distrib]
    simp⟩

theorem rootVector_reverse [One K] (i j : Fin (n+1)) :
    -(rootVector (K:=K) i j) = rootVector j i := by
  apply Subtype.ext
  change -(Pi.single (M:=fun _ : Fin (n+1) => K) j (1 : K) - Pi.single (M:=fun _ : Fin (n+1) => K) i 1) = _
  exact neg_sub _ _

theorem rootVector_triangle [One K] (i j k : Fin (n+1)) :
    rootVector (K:=K) i j + rootVector j k + rootVector k i = 0 := by
  apply Subtype.ext
  change (Pi.single (M:=fun _ : Fin (n+1) => K) j (1 : K)-Pi.single (M:=fun _ : Fin (n+1) => K) i 1)+(Pi.single (M:=fun _ : Fin (n+1) => K) k 1-Pi.single (M:=fun _ : Fin (n+1) => K) j 1)+
    (Pi.single (M:=fun _ : Fin (n+1) => K) i 1-Pi.single (M:=fun _ : Fin (n+1) => K) k 1) = 0
  abel

theorem cutSum_single (s : FinOrder (n+1)) (i : Fin (n+1)) (a : K) (l : ℕ) :
    cutSum s (Pi.single (M:=fun _ : Fin (n+1) => K) i a) l = if atPos s i < l then a else 0 := by
  let j := s.symm i
  have H (k) (hk : k ≠ j) : Pi.single (M:=fun _ : Fin (n+1) => K) i a (s k) = 0 := by
    apply Pi.single_eq_of_ne
    intro h
    apply hk
    exact s.injective (h.trans (s.apply_symm_apply i).symm)
  have he : Pi.single (M:=fun _ : Fin (n+1) => K) i a (s j) = a := by simp [j]
  unfold cutSum
  by_cases h : atPos s i < l
  · have hm : j ∈ cutIndices n l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.sum_eq_single_of_mem j hm (fun k _ hk => H k hk),he,ite_eq_left h]
  · have hm : j ∉ cutIndices n l := fun hk => h (Finset.mem_filter.mp hk).2
    rw [Finset.sum_eq_zero (fun k hk => H k (fun h => hm (h ▸ hk))),ite_eq_right h]

theorem prefixCoord_root [One K] (s : FinOrder (n+1)) (i j : Fin (n+1)) (k : Fin n) :
    prefixCoord s (rootVector (K:=K) i j) k =
      (if atPos s i < k.val+1 then 1 else 0) - (if atPos s j < k.val+1 then 1 else 0) := by
  unfold prefixCoord rootVector
  change -(∑ l ∈ cutIndices n (k.val+1), (Pi.single (M:=fun _ : Fin (n+1) => K) j (1 : K) (s l) - Pi.single (M:=fun _ : Fin (n+1) => K) i (1 : K) (s l))) = _
  rw [Finset.sum_sub_distrib,neg_sub]
  exact congrArg₂ (· - ·) (cutSum_single s i 1 _) (cutSum_single s j 1 _)

theorem prefixChart_adjacent [One K] (s : FinOrder (n+1)) (k : Fin n) :
    prefixChart s (rootVector (K:=K) (s k.castSucc) (s k.succ)) =
      Pi.single (M:=fun _ : Fin n => K) k (1 : K) := by
  funext l
  change prefixCoord s _ l = _
  rw [prefixCoord_root]
  simp only [atPos,Equiv.symm_apply_apply,Fin.val_castSucc,Fin.val_succ]
  by_cases h : l=k
  · subst l
    simp
  by_cases hl : l<k
  · have h₁ : ¬ k.val < l.val+1 := by omega
    have h₂ : ¬ k.val+1 < l.val+1 := by omega
    simp [h₁,h₂,Pi.single_eq_of_ne h]
  · have h₁ : k.val < l.val+1 := by omega
    have h₂ : k.val+1 < l.val+1 := by
      have hh : k.val ≠ l.val := fun H => h (Fin.ext H.symm)
      omega
    simp [h₁,h₂,Pi.single_eq_of_ne h]

def zeroSumSubmodule (n : ℕ) : Submodule ℝ (Fin (n+1) → ℝ) where
  toAddSubmonoid := (zeroSumAddSubgroup n ℝ).toAddSubmonoid
  smul_mem' r x hx := by
    change ∑ i, x i = 0 at hx
    change ∑ i, r • x i = 0
    rw [← Finset.smul_sum,hx,smul_zero]

abbrev RealZeroSum (n : ℕ) := zeroSumSubmodule n

def realPrefixChart (s : FinOrder (n+1)) : RealZeroSum n ≃ₗ[ℝ] (Fin n → ℝ) where
  toAddEquiv := prefixChart s
  map_smul' r v := by
    funext k
    change -(∑ i ∈ cutIndices n (k.val+1), r • v.val (s i)) =
      r • (-(∑ i ∈ cutIndices n (k.val+1),v.val (s i)))
    rw [← Finset.smul_sum,smul_neg]

def intRealEmbed (n : ℕ) : ZeroSumVec n ℤ →+ RealZeroSum n where
  toFun x := ⟨fun i => (x.val i : ℝ),by
    change ∑ i, (x.val i : ℝ) = 0
    exact_mod_cast (show ∑ i, x.val i = 0 from x.property)⟩
  map_zero' := by
    apply Subtype.ext
    ext i
    exact Int.cast_zero
  map_add' x y := by
    apply Subtype.ext
    funext i
    exact Int.cast_add _ _

theorem prefixChart_agree (s : FinOrder (n+1)) (v : ZeroSumVec n ℤ) (i : Fin n) :
    realPrefixChart s (intRealEmbed n v) i = ((prefixChart (K:=ℤ) s v i : ℤ) : ℝ) := by
  change -(∑ j ∈ cutIndices n (i.val+1), (v.val (s j) : ℝ)) =
    ((-(∑ j ∈ cutIndices n (i.val+1), v.val (s j)) : ℤ) : ℝ)
  push_cast
  rfl

theorem intRealEmbed_root (i j : Fin (n+1)) :
    intRealEmbed n (rootVector i j) = (rootVector i j : RealZeroSum n) := by
  apply Subtype.ext
  funext k
  change ((Pi.single (M:=fun _ : Fin (n+1) => ℤ) j 1 k - Pi.single (M:=fun _ : Fin (n+1) => ℤ) i 1 k : ℤ) : ℝ) =
    Pi.single (M:=fun _ : Fin (n+1) => ℝ) j 1 k - Pi.single (M:=fun _ : Fin (n+1) => ℝ) i 1 k
  by_cases hi : k=i <;> by_cases hj : k=j <;> simp [Pi.single_apply,hi,hj,eq_comm]

#print axioms prefixChart_adjacent
#print axioms intRealEmbed_root
end KiwiLean.Speyer.Structure
