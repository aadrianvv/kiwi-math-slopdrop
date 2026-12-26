import KiwiLean.R404.Dec26LocalWest
import Mathlib.Data.Finset.Max

/-! A genuinely multi-interval same-sample extension. If all the physical
intervals on one west wall share a coordinate, every subunion is a real
interval. Requiring a common target, not a common endpoint of the paths,
therefore recovers the *entire* joint avoidance table from ordinary single
interval hits. This does not price two separated source intervals. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead
open Set
open scoped Classical
noncomputable section

def bankEvent (V P : ℕ → Set Site) (N : ℕ → ℕ) (u v : ℤ) (n : ℕ) : Set Config :=
  {ω | ∃ x ∈ P n, ∃ y ∈ westPort (N n) (u*(n:ℤ)+1) (v*(n:ℤ)),
    Walk (openSites ω ∩ V n) x y}

theorem finite_bank_hull {ι : Type*} (F : Finset ι) (ne : F.Nonempty) (u v : ι → ℤ)
    (b : ℤ) (mid : ∀ i ∈ F, u i ≤ b ∧ b ≤ v i) (V P : ℕ → Set Site) (N : ℕ → ℕ) :
    ∃ i ∈ F, ∃ j ∈ F, (∀ t ∈ F,u i ≤ u t ∧ v t ≤ v j) ∧
      ∀ n, (⋃ t : F, bankEvent V P N (u t) (v t) n) = bankEvent V P N (u i) (v j) n := by
  obtain ⟨i,hi,low⟩ := F.exists_min_image u ne
  obtain ⟨j,hj,high⟩ := F.exists_max_image v ne
  refine ⟨i,hi,j,hj,fun t h => ⟨low t h,high t h⟩,?_⟩
  intro n
  have pos : (0:ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
  ext ω
  constructor
  · intro H
    obtain ⟨t, x,hx,y,hy,path⟩ := mem_iUnion.mp H
    have le := mul_le_mul_of_nonneg_right (low t t.2) pos
    have he := mul_le_mul_of_nonneg_right (high t t.2) pos
    have yl : u t * (n:ℤ) ≤ y.2 := by simpa only [add_sub_cancel_right] using hy.2.1
    have yl' : u i * (n:ℤ) + 1 - 1 ≤ y.2 := by simpa only [add_sub_cancel_right] using le.trans yl
    exact ⟨x,hx,y,⟨hy.1,yl',hy.2.2.trans he⟩,path⟩
  rintro ⟨x,hx,y,hy,path⟩
  by_cases left : y.2 ≤ b*(n:ℤ)
  · have ub := mul_le_mul_of_nonneg_right (mid i hi).2 pos
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,x,hx,y,⟨hy.1,hy.2.1,left.trans ub⟩,path⟩
  have lb := mul_le_mul_of_nonneg_right (mid j hj).1 pos
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,x,hx,y,⟨hy.1,by simpa only [add_sub_cancel_right] using lb.trans (le_of_not_ge left),hy.2.2⟩,path⟩

#print axioms finite_bank_hull
end
end KiwiLean.R404.Triangular.Drive.ArcRead

