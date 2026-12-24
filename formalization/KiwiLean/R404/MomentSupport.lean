import KiwiLean.R404.MomentNet

/-! # Annular supports in the thinning of a finite family of pivotal sites

Each already exposed site has an owner among the surviving centers.
If another center is less than twice the owner distance away, its
inner radius already covers the exposure. This leaves space for
independent annuli at the next scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

def Covered (A : Finset Site) (d : ℕ) (h : Site → ℕ) (U : Set Site) : Prop :=
  ∀ p ∈ U, ∃ k ∈ A, latticeDist k p ≤ 4*d ∧
    ∀ z ∈ A, latticeDist z k ≤ 2*latticeDist k p → latticeDist z p ≤ h z

def update (A B : Finset Site) (d : ℕ) (h : Site → ℕ) (z : Site) :=
  if z ∈ Near A B d then 18*d else h z

def rings (X : Finset Site) (d : ℕ) (h : Site → ℕ) := ⋃ i ∈ X, band i (h i) (d/4)

theorem rings_finite (X : Finset Site) (d : ℕ) (h : Site → ℕ) : (rings X d h).Finite :=
  X.finite_toSet.biUnion fun _ _ => finite_band ..

theorem rings_mono {X Y : Finset Site} (sub : X ⊆ Y) (d : ℕ) (h : Site → ℕ) :
    rings X d h ⊆ rings Y d h :=
  fun _ hx => by
    obtain ⟨i,hi,z⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,sub hi,z⟩

theorem prior_disjoint {A : Finset Site} {d : ℕ} {h : Site → ℕ} {U : Set Site}
    (sp : Spaced A d) (cov : Covered A d h U) :
    Disjoint U (rings A d h) := by
  apply disjoint_left.mpr
  intro p hp hx
  obtain ⟨z,hz,hp',off⟩ := mem_iUnion₂.mp hx
  have up : latticeDist z p ≤ d/4 := hp'
  obtain ⟨k,hk,_,read⟩ := cov p hp
  apply off
  apply read z hz
  have tri := latticeDist_triangle z p k
  rw [latticeDist_comm p k] at tri
  by_cases eq : z = k
  · rw [eq,latticeDist_self];omega
  have := sp z hz k hk eq
  omega

theorem peer_disjoint {d : ℕ} {i j : Site} (dp : 1 ≤ d) (sep : d ≤ latticeDist i j)
    (h : Site → ℕ) : Disjoint (band i (h i) (d/4)) (band j (h j) (d/4)) := by
  apply disjoint_left.mpr
  intro p a b
  have x : latticeDist i p ≤ d/4 := a.1
  have y : latticeDist j p ≤ d/4 := b.1
  have tri := latticeDist_triangle i p j
  rw [latticeDist_comm p j] at tri
  omega

theorem update_covered {A B : Finset Site} {d : ℕ} {h : Site → ℕ} {U : Set Site}
    (dp : 1 ≤ d) (sp : Spaced A d) (cov : Covered A d h U) (sub : B ⊆ A)
    (close : ∀ i ∈ A \ B, ∃ j ∈ B, latticeDist i j ≤ 2*d) :
    Covered B (2*d) (update A B d h) (U ∪ rings (Near A B d) d h) := by
  intro p hp
  have claim : ∃ k ∈ A, latticeDist k p ≤ 4*d ∧
      ∀ z ∈ B, latticeDist z k ≤ 2*latticeDist k p →
        latticeDist z p ≤ update A B d h z := by
    rcases hp with old|new
    · obtain ⟨k,hk,b,read⟩ := cov p old
      refine ⟨k,hk,b,?_⟩
      intro z hz near
      unfold update
      split
      · have := latticeDist_triangle z k p
        omega
      exact read z (sub hz) near
    obtain ⟨k,hk,a,_⟩ := mem_iUnion₂.mp new
    have low : latticeDist k p ≤ d/4 := a
    have ha := (Finset.mem_filter.mp hk).1
    refine ⟨k,ha,by omega,?_⟩
    intro z hz near
    have eq : z = k := by
      by_contra ne
      have := sp z (sub hz) k ha ne
      omega
    rw [eq,update,ite_eq_left hk]
    omega
  obtain ⟨k,hk,low,read⟩ := claim
  by_cases yes : k ∈ B
  · exact ⟨k,yes,by omega,read⟩
  have rem := Finset.mem_sdiff.mpr ⟨hk,yes⟩
  obtain ⟨j,hj,short⟩ := close k rem
  rw [latticeDist_comm] at short
  have tri := latticeDist_triangle j k p
  refine ⟨j,hj,by omega,?_⟩
  intro z hz near
  have m : z ∈ Near A B d := Finset.mem_filter.mpr
    ⟨sub hz,k,rem,by have := latticeDist_triangle z j k;omega⟩
  rw [update,ite_eq_left m]
  have := latticeDist_triangle z j p
  omega

#print axioms prior_disjoint
#print axioms update_covered
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
