import KiwiLean.R404.RingRoughFilledBits

/-! A fixed finite list of tuple coordinates implements the paint in
every domain on every sufficiently fine mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set RimRead GPSLocal
open scoped Classical

def chosenIndices {k : ℕ} (σ : Fin k → Bool) (b : Bool) :=
  Finset.univ.toList.filter (fun i => σ i == b)

def patch {k : ℕ} (f : Fin k → Site) (r : ℕ) (D : Set Site) (i : Fin k) :=
  D ∩ boxAround (f i) r

def exterior {k : ℕ} (f : Fin k → Site) (r : ℕ) (D : Set Site) (b : Bool) (ω : Config) :=
  paintExteriorColor (Finset.univ.image f) r ω b D

theorem filled_mem {k : ℕ} (C : Fin k → Set Site) (W : Set Site)
    (l : List (Fin k)) (x : Site) :
    x ∈ filled C W l ↔ x ∈ W ∨ ∃ i ∈ l, x ∈ C i := by
  induction l with
  | nil => simp [filled]
  | cons i l ih => simp only [filled,mem_union,ih,List.mem_cons]; aesop

theorem tagged_filled {k r : ℕ} {f : Fin k → Site}
    (apart : Pairwise fun i j => 2*r+1 < latticeDist (f i) (f j))
    (D : Set Site) (σ : Fin k → Bool) (ω : Config) (b : Bool) :
    {z | z ∈ D ∧ taggedPaint f r σ ω z = b} =
      filled (patch f r D) (exterior f r D b ω) (chosenIndices σ b) := by
  ext z
  simp only [filled_mem,chosenIndices,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,
    beq_iff_eq,patch,exterior,paintExteriorColor,mem_inter_iff,mem_ofPred_eq]
  by_cases out : z ∈ paintExterior (Finset.univ.image f) r
  · have no (i : Fin k) : z ∉ boxAround (f i) r :=
      out _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
    simp [taggedPaint,out,no]
  have yes : ∃ i, z ∈ boxAround (f i) r := by
    by_contra! h
    apply out
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h i
  obtain ⟨i,hi⟩ := yes
  have unique (j) (hj : z ∈ boxAround (f j) r) : j = i := by
    by_contra ne
    have low := apart ne
    have tri := latticeDist_triangle (f j) z (f i)
    rw [latticeDist_comm z (f i)] at tri
    change latticeDist (f j) z ≤ r at hj
    change latticeDist (f i) z ≤ r at hi
    omega
  have color : (∃ j, z ∈ boxAround (f j) r ∧ σ j = true) ↔ σ i = true := by
    constructor
    · rintro ⟨j,hj,h⟩; rwa [unique j hj] at h
    exact fun h => ⟨i,hi,h⟩
  have eq : taggedPaint f r σ ω z = σ i := by
    simp only [taggedPaint,ite_eq_right out,color]
    cases σ i <;> rfl
  simp only [eq,out,false_and,and_false,false_or]
  constructor
  · exact fun h => ⟨i,h.2,h.1,hi⟩
  rintro ⟨j,hj,h,hz⟩
  exact ⟨h,by rwa [unique j hz] at hj⟩

theorem patch_apart {k r : ℕ} {f : Fin k → Site}
    (apart : Pairwise fun i j => 2*r+1 < latticeDist (f i) (f j)) (D : Set Site) :
    Pairwise fun i j => Disjoint (patch f r D i) (shore (patch f r D j)) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro x hx ⟨z,hz,adj⟩
  exact separate_paint_shoulders _ _ _ (apart ne) _ hx.2 _ hz.2 adj

#print axioms tagged_filled
#print axioms patch_apart
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
