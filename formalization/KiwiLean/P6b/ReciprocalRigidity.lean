import KiwiLean.P6b.ReciprocalRecords
import KiwiLean.P6b.EvaluatedDeletions

/-! P6b reciprocal boundary: evaluate the one- and two-vertex inequalities
on the selected records and force a unique negligible-neighbor class. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter Real
open scoped Topology
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] {I : Type}

/-- Normalization uses the original vertex count in both fractions. -/
def OneCheck (t : ℕ) (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ →
  ∀ (u : ∀ j, V (φ j)) (z : ℝ) (J : Finset I), z ∈ Set.Icc (0:ℝ) 1 →
    Tendsto (fun j ↦ nonadjFrac (G (φ j)) (u j)) atTop (𝓝 z) →
    (∀ i ∉ J, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ j in atTop, η ≤ neighborMass (G (φ j)) (c (φ j)) (u j) i) →
    multiplier t z ≤ ∑ _i ∈ J, pivot t

variable [∀ j, Nonempty (V j)] [Fintype I]

theorem oneDeletion_sparse (t : ℕ) (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (c : ∀ j, V j → I)
    (hp : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (pivot t)))
    (hdel : OneCheck t G c) :
    SparseAssignments G c := by
  unfold SparseAssignments Uniform.SparseChoices
  intro φ hφ u
  obtain ⟨ψ,hψ,z,w,hz₀,hw₀,hz,hw⟩ :=
    vertex_profile_subseq (V := fun j ↦ V (φ j)) (fun j ↦ G (φ j)) (fun j ↦ c (φ j)) u
  let J := univ.filter (fun i ↦ w i = 0)
  have hmass (i : I) : Tendsto (fun j ↦ partMass (c (φ (ψ j))) i) atTop
      (𝓝 (pivot t)) :=
    (hp i).comp (hφ.comp hψ).tendsto_atTop
  have hlo := hdel (φ ∘ ψ) (hφ.comp hψ) (fun j ↦ u (ψ j)) z J hz₀ hz
  have hl : multiplier t z ≤ ∑ _i ∈ J, pivot t := by
    apply hlo
    intro i hi
    have hpos : 0 < w i := lt_of_le_of_ne (hw₀ i).1
      (fun he ↦ hi (mem_filter.mpr ⟨mem_univ _,he.symm⟩))
    exact ⟨w i / 2,half_pos hpos,((tendsto_order.mp (hw i)).1 (w i / 2) (half_lt_self hpos)).mono
      (fun _ hh ↦ hh.le)⟩
  have hu := limit_partMass_le (V := fun j ↦ V (φ (ψ j)))
    (fun j ↦ G (φ (ψ j))) (fun j ↦ c (φ (ψ j))) (fun j ↦ u (ψ j))
    (fun _ ↦ pivot t) w z J hmass hz hw
    (fun i hi ↦ (mem_filter.mp hi).2)
  obtain ⟨i,hJ,hzi⟩ := deletion_rigidity t J hl hu
  have hi : i ∈ J := by rw [hJ]; exact mem_singleton_self _
  have hwz : w i = 0 := (mem_filter.mp hi).2
  have hw' := hw i
  rw [hwz] at hw'
  refine ⟨ψ,hψ,i,hw',?_⟩
  simp_rw [outsideMiss_eq]
  have h := (hz.add hw').sub (hmass i)
  rw [add_zero,← hzi,sub_self] at h
  exact h

variable [DecidableEq I] [Nonempty I] {t : ℕ} {H : ℝ → ℝ}

theorem oneDeletion_of_records (g : ℕ → GraphPoint) (c : ∀ j, (g j).V → I)
    (L : PartLimits (v := fun _ ↦ pivot t) g c)
    (hs : ∑ _i : I, pivot t = 1)
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (large : ∀ j, 1 < (g j).n) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (score t H) (g j) 4 (ε j))
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
        ((∑ _i : I, pivot t * Real.log (pivot t))-e)) ≤ (g j).vol) :
    OneCheck t (fun j ↦ (g j).graph) c := by
  intro φ hφ u z J _ hz hsize
  let G (j : ℕ) := g (φ j)
  let C (j : ℕ) := c (φ j)
  have he' := he.comp hφ.tendsto_atTop
  have hn' := hn.comp hφ.tendsto_atTop
  have hnR : Tendsto (fun j ↦ ((G j).n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn'
  have hp' := hp.comp hφ.tendsto_atTop
  have hz' : Tendsto (fun j ↦ (closedNondegree (G j).graph (u j):ℝ)/(G j).n) atTop (𝓝 z) := by
    simpa only [point_nondegree_eq] using hz
  have H := point_record_volume_one G u (fun j ↦ large (φ j)) (ε ∘ φ) he'
    (fun j ↦ hr (φ j)) h ht hnR hp' hz'
  have L' : PartLimits (v := fun _ ↦ pivot t) G C :=
    ⟨fun i ↦ (L.1 i).comp hφ.tendsto_atTop,L.2.comp hφ.tendsto_atTop⟩
  have hvol' (e : ℝ) (he : 0 < e) := hφ.tendsto_atTop.eventually (hvol e he)
  exact H.trans (upper_volume_one G C L' (fun _ ↦ pivot_pos t) hs hn' hvol' u (fun j ↦ large (φ j)) J hsize)

theorem twoDeletion_of_records (g : ℕ → GraphPoint) (c : ∀ j, (g j).V → I)
    (L : PartLimits (v := fun _ ↦ pivot t) g c)
    (hs : ∑ _i : I, pivot t = 1)
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (large : ∀ j, 2 < (g j).n) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (score t H) (g j) 4 (ε j))
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
        ((∑ _i : I, pivot t * Real.log (pivot t))-e)) ≤ (g j).vol) :
    PairDeletionCheck (fun j ↦ (g j).graph) c (fun _ ↦ pivot t) := by
  intro φ hφ u w i edge hz hz' hsize
  let G (j : ℕ) := g (φ j)
  let C (j : ℕ) := c (φ j)
  let w' (j : ℕ) : Remaining (u j) := ⟨w j,(edge j).ne.symm⟩
  have hg (j : ℕ) : 1 < (G j).n := by have H := large (φ j); exact (by omega : 1 < (g (φ j)).n)
  have hg' (j : ℕ) : 1 < ((G j).drop (u j) (hg j)).n := by
    rw [GraphPoint.drop_n]
    have H := large (φ j)
    change 1 < (g (φ j)).n-1
    omega
  have hn' := hn.comp hφ.tendsto_atTop
  have hnR : Tendsto (fun j ↦ ((G j).n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn'
  have hp' := hp.comp hφ.tendsto_atTop
  have hz₁ : Tendsto (fun j ↦ (closedNondegree (G j).graph (u j):ℝ)/(G j).n) atTop (𝓝 (pivot t)) := by
    simpa only [point_nondegree_eq] using hz
  have hz₂ : Tendsto (fun j ↦ (closedNondegree (G j).graph (w' j).val:ℝ)/(G j).n) atTop (𝓝 (pivot t)) := by
    simpa only [point_nondegree_eq] using hz'
  have H := point_record_volume_two G u hg w' hg' (ε ∘ φ) (he.comp hφ.tendsto_atTop)
    (fun j ↦ hr (φ j)) h ht hnR hp' hz₁ hz₂
  rw [multiplier_pivot, ← sq] at H
  have L' : PartLimits (v := fun _ ↦ pivot t) G C :=
    ⟨fun l ↦ (L.1 l).comp hφ.tendsto_atTop,L.2.comp hφ.tendsto_atTop⟩
  have hvol' (e : ℝ) (he : 0 < e) := hφ.tendsto_atTop.eventually (hvol e he)
  obtain ⟨η,hη,hη'⟩ := hsize
  have hsz (l : I) (hl : l ∉ ({i}:Finset I)) : ∃ η > 0, ∀ᶠ j in atTop,
      η ≤ ((pairNeighbors (G j).graph (C j) (u j) (w' j).val l).card:ℝ)/(G j).n := by
    refine ⟨η,hη,?_⟩
    filter_upwards [hη'] with j hj
    have H : (0:ℝ) < (G j).n := by exact_mod_cast (Fintype.card_pos (α:=(G j).V))
    exact (le_div_iff₀ H).mpr (hj l (by simpa using hl))
  have U := upper_volume_two G C L' (fun _ ↦ pivot_pos t) hs hn' hvol' u hg w' hg' edge {i} hsz
  rw [Finset.sum_singleton] at U
  exact H.trans U

#print axioms oneDeletion_sparse
#print axioms oneDeletion_of_records
#print axioms twoDeletion_of_records
end
end KiwiLean.P6b.Reciprocal
