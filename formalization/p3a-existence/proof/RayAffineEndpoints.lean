import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

namespace KiwiLean.P3a

theorem affine_constraint_up (a b k : ℤ) (ha : 0<a) :
    0 ≤ a*k+b ↔ -(b/a)≤k := by
  have H : -(b/a)≤k ↔ -k≤b/a := by omega
  rw [H,Int.le_ediv_iff_mul_le ha]
  constructor <;> intro H <;> linarith only [H, show -k*a = -(a*k) by ring]

theorem affine_constraint_down (a b k : ℤ) (ha : a<0) :
    0 ≤ a*k+b ↔ k≤b/(-a) := by
  rw [Int.le_ediv_iff_mul_le (by omega : 0 < -a)]
  constructor <;> intro H <;> linarith only [H,show k*(-a) = -(a*k) by ring]

/-- One step of ray summation turns every integral affine cell into an interval
for the summation index, with separate constraints on the base point. -/
theorem affine_ray_section {ι : Type*} (I : Finset ι) (s b : ι→ℤ)
    (L U : ℤ) :
    ∃ (lo hi : ℤ),
      (lo=L ∨ ∃ i∈I,0<s i ∧ lo=-(b i/s i)) ∧
      (hi=U ∨ ∃ i∈I,s i<0 ∧ hi=b i/(-s i)) ∧
      ∀ k : ℤ, (L≤k ∧ k≤U ∧ ∀ i∈I,0≤s i*k+b i) ↔
        (lo≤k ∧ k≤hi ∧ ∀ i∈I,s i=0 → 0≤b i) := by
  classical
  let Ipos := I.filter (fun i => 0<s i)
  let Ineg := I.filter (fun i => s i<0)
  let A := insert L (Ipos.image fun i => -(b i/s i))
  let B := insert U (Ineg.image fun i => b i/(-s i))
  let lo := A.max' (Finset.insert_nonempty _ _)
  let hi := B.min' (Finset.insert_nonempty _ _)
  have hlo : lo∈A := Finset.max'_mem _ _
  have hhi : hi∈B := Finset.min'_mem _ _
  refine ⟨lo,hi,?_,?_,?_⟩
  · rcases Finset.mem_insert.mp hlo with h | h
    · exact Or.inl h
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,he.symm⟩
  · rcases Finset.mem_insert.mp hhi with h | h
    · exact Or.inl h
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,he.symm⟩
  intro k
  constructor
  · rintro ⟨hle,hle',hI⟩
    refine ⟨Finset.max'_le A _ k ?_,Finset.le_min' B _ k ?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hle
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hI',hs⟩ := Finset.mem_filter.mp hi
        exact (affine_constraint_up (s i) (b i) k hs).mp (hI i hI')
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hle'
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hI',hs⟩ := Finset.mem_filter.mp hi
        exact (affine_constraint_down (s i) (b i) k hs).mp (hI i hI')
    · intro i hi hs
      simpa [hs] using hI i hi
  · rintro ⟨hle,hle',hzero⟩
    refine ⟨(Finset.le_max' _ _ (Finset.mem_insert_self _ _)).trans hle,
      hle'.trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases lt_trichotomy (s i) 0 with hn | hz | hp
    · have hM : b i/(-s i)∈B :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩,rfl⟩)
      exact (affine_constraint_down (s i) (b i) k hn).mpr (hle'.trans (Finset.min'_le _ _ hM))
    · simpa [hz] using hzero i hi hz
    · have hM : -(b i/s i)∈A :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hp⟩,rfl⟩)
      exact (affine_constraint_up (s i) (b i) k hp).mpr ((Finset.le_max' _ _ hM).trans hle)

theorem floor_affine_on_residue (a b c : ℤ) (hc : c≠0) :
    (a+c*b)/c=a/c+b := by rw [mul_comm c b, Int.add_mul_ediv_right _ _ hc]

#print axioms affine_ray_section
end KiwiLean.P3a
