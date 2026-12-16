import KiwiLean.R404.TriangularSingleContactNesting

/-! R404: the induced lattice graph of two cycles with at least two
common vertices is connected after deleting any one vertex. This
checks the biconnectivity premise of the classical planar
outer-face-cycle lemma in the multi-contact case. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

def HasTwoContacts (C D : LatticeCycle) : Prop :=
  ∃ x ∈ C.vertices ∩ D.vertices, ∃ y ∈ C.vertices ∩ D.vertices, x ≠ y

def ConnectedAfterDeletion (V : Set Site) : Prop :=
  ∀ q : Site, ∀ x ∈ V \ ({q} : Set Site), ∀ y ∈ V \ ({q} : Set Site),
    Walk (V \ ({q} : Set Site)) x y

theorem LatticeCycle.walk_delete_any_vertex (C : LatticeCycle) {q x y : Site}
    (hx : x ∈ C.vertices \ ({q} : Set Site)) (hy : y ∈ C.vertices \ ({q} : Set Site)) :
    Walk (C.vertices \ ({q} : Set Site)) x y := by
  by_cases hq : q ∈ C.vertices
  · exact C.walk_delete_vertex hq hx hy
  · have hs : C.vertices ⊆ C.vertices \ ({q} : Set Site) := by
      intro z hz
      exact ⟨hz,fun h => hq ((show z = q from h) ▸ hz)⟩
    exact (C.walk_vertices hx.1 hy.1).mono hs

theorem connectedAfterDeletion_union_of_twoContacts {C D : LatticeCycle} (h : HasTwoContacts C D) :
    ConnectedAfterDeletion (C.vertices ∪ D.vertices) := by
  intro q x hx y hy
  obtain ⟨a,ha,b,hb,hab⟩ := h
  have hc : ∃ c ∈ C.vertices ∩ D.vertices, c ≠ q := by
    by_cases hqa : a = q
    · exact ⟨b,hb,fun hqb => hab (hqa.trans hqb.symm)⟩
    · exact ⟨a,ha,hqa⟩
  obtain ⟨c,hc,hqc⟩ := hc
  have hconn {v : Site} (hv : v ∈ (C.vertices ∪ D.vertices) \ ({q} : Set Site)) :
      Walk ((C.vertices ∪ D.vertices) \ ({q} : Set Site)) v c := by
    rcases hv with ⟨hv,hqv⟩
    rcases hv with hv | hv
    · have hsub : C.vertices \ ({q} : Set Site) ⊆ (C.vertices ∪ D.vertices) \ ({q} : Set Site) := by
        intro z hz
        exact ⟨Or.inl hz.1,hz.2⟩
      exact (C.walk_delete_any_vertex ⟨hv,hqv⟩ ⟨hc.1,hqc⟩).mono hsub
    · have hsub : D.vertices \ ({q} : Set Site) ⊆ (C.vertices ∪ D.vertices) \ ({q} : Set Site) := by
        intro z hz
        exact ⟨Or.inr hz.1,hz.2⟩
      exact (D.walk_delete_any_vertex ⟨hv,hqv⟩ ⟨hc.2,hqc⟩).mono hsub
  exact (hconn hx).trans (hconn hy).symm

namespace AnnularCandidate

variable {center : Site} {t : ℕ}

theorem twoContacts_of_not_inside_comparable (C D : AnnularCandidate center t)
    (h : ¬ (C.inside ⊆ D.inside ∨ D.inside ⊆ C.inside)) :
    HasTwoContacts C.val D.val := by
  by_cases hd : Disjoint C.boundary D.boundary
  · exact (h (inside_comparable_of_boundary_disjoint C D hd)).elim
  · obtain ⟨q,hqC,hqD⟩ := Set.not_disjoint_iff_nonempty_inter.mp hd
    by_cases hs : C.boundary ∩ D.boundary ⊆ ({q} : Set Site)
    · exact (h (inside_comparable_of_one_contact C D q hs hqC hqD)).elim
    · obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hs
      exact ⟨z,hz,q,⟨hqC,hqD⟩,hz'⟩

/-- A surrounding cycle has at least three boundary sites: use east,
west, and north walks to escape its containing box and look at the
first exit vertices. -/
theorem three_le_ncard_boundary (C : AnnularCandidate center t) :
    3 ≤ C.boundary.ncard := by
  have hc : center ∈ C.inside := C.val.center_mem_inside C.property.1.1
  let e : Site := (center.1+(t : ℤ)+1,center.2)
  let w : Site := (center.1-(t : ℤ)-1,center.2)
  let n : Site := (center.1,center.2+(t : ℤ)+1)
  have he : e ∉ boxAround center t := by
    rw [boxAround_eq_prod]
    intro h
    have hh := h.1.2
    change e.1 ≤ center.1+(t : ℤ) at hh
    unfold e at hh; omega
  have hw : w ∉ boxAround center t := by
    rw [boxAround_eq_prod]
    intro h
    have hh := h.1.1
    change center.1-(t : ℤ) ≤ w.1 at hh
    unfold w at hh; omega
  have hn : n ∉ boxAround center t := by
    rw [boxAround_eq_prod]
    intro h
    have hh := h.2.2
    change n.2 ≤ center.2+(t : ℤ) at hh
    unfold n at hh; omega
  have hce : center.1 ≤ e.1 := by unfold e; omega
  have hcw : w.1 ≤ center.1 := by unfold w; omega
  have hcn : center.2 ≤ n.2 := by unfold n; omega
  have hwe : Walk (Icc center.1 e.1 ×ˢ ({center.2} : Set ℤ)) center e :=
    walk_integer_row (Set.mem_singleton _) ⟨le_rfl,hce⟩ ⟨hce,le_rfl⟩
  have hww : Walk (Icc w.1 center.1 ×ˢ ({center.2} : Set ℤ)) center w :=
    walk_integer_row (Set.mem_singleton _) ⟨hcw,le_rfl⟩ ⟨le_rfl,hcw⟩
  have hwn : Walk (({center.1} : Set ℤ) ×ˢ Icc center.2 n.2) center n :=
    walk_integer_column (Set.mem_singleton _) ⟨le_rfl,hcn⟩ ⟨hcn,le_rfl⟩
  have hhit {U : Set Site} {b : Site} (hwalk : Walk U center b) (h : b ∉ boxAround center t) :
      ∃ x ∈ C.boundary, x ∈ U := by
    rcases hwalk.stay_or_first_exit hc with hstay | ⟨a,b,ha,hab,hb,hb'⟩
    · exact (h (C.inside_subset_box hstay.target_mem.2)).elim
    · exact ⟨b,C.val.adjacent_leave_inside ha.target_mem.2 hab hb',hb⟩
  obtain ⟨x,hx,hx'⟩ := hhit hwe he
  obtain ⟨y,hy,hy'⟩ := hhit hww hw
  obtain ⟨z,hz,hz'⟩ := hhit hwn hn
  have hne {a : Site} (ha : a ∈ C.boundary) : a ≠ center :=
    fun h => C.property.1.1 (h ▸ ha)
  have hx₂ : x.2 = center.2 := hx'.2
  have hy₂ : y.2 = center.2 := hy'.2
  have hz₁ : z.1 = center.1 := hz'.1
  have hx₀ : center.1 ≤ x.1 := hx'.1.1
  have hy₀ : y.1 ≤ center.1 := hy'.1.2
  have hx₁ : center.1 < x.1 := lt_of_le_of_ne hx₀
    (fun h => hne hx (Prod.ext h.symm hx₂))
  have hy₁ : y.1 < center.1 := lt_of_le_of_ne hy₀
    (fun h => hne hy (Prod.ext h hy₂))
  have hxy : x ≠ y := by intro h; rw [h] at hx₁; omega
  have hxz : x ≠ z := by intro h; rw [h,hz₁] at hx₁; omega
  have hyz : y ≠ z := by intro h; rw [h,hz₁] at hy₁; omega
  have hsub : ({x,y,z} : Set Site) ⊆ C.boundary := by
    intro a ha
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hcard : ({x,y,z} : Set Site).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy,hxz]),Set.ncard_insert_of_notMem (by simp [hyz]),
      Set.ncard_singleton]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub ((finite_boxAround center t).subset C.boundary_subset_box)

end AnnularCandidate

#print axioms connectedAfterDeletion_union_of_twoContacts
#print axioms AnnularCandidate.twoContacts_of_not_inside_comparable
#print axioms AnnularCandidate.three_le_ncard_boundary

end KiwiLean.R404.Triangular
