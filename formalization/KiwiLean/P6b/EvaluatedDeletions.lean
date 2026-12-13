import KiwiLean.P6b.RecordUpper
import KiwiLean.P6b.VertexRigidity
import KiwiLean.P6b.NoInternalEdges

/-! Feed the evaluated one- and two-vertex record inequalities into the
rigidity statements, uniformly over subsequences and chosen vertices. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter Real
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {t : ℕ} {p : ℝ} {H : ℝ → ℝ} {v : I → ℝ}

theorem point_nondegree_eq (g : GraphPoint) (u : g.V) :
    nonadjFrac g.graph u = (closedNondegree g.graph u : ℝ)/g.n := by
  unfold nonadjFrac TightLaw.absent closedNondegree missedBy GraphPoint.n
  rw [sum_boole]

theorem oneDeletion_of_records (g : ℕ → GraphPoint) (c : ∀ j, (g j).V → I)
    (L : PartLimits (v:=v) g c)
    (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (large : ∀ j, 1 < (g j).n) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (g j) 4 (ε j))
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
        ((∑ i, v i*Real.log (v i))-e)) ≤ (g j).vol) :
    OneDeletion (fun j ↦ (g j).graph) c v (largeMass t p) (smallMass t p) := by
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
    (fun j ↦ hr (φ j)) h ht hl hu hnR hp' hz'
  have L' : PartLimits (v:=v) G C :=
    ⟨fun i ↦ (L.1 i).comp hφ.tendsto_atTop,L.2.comp hφ.tendsto_atTop⟩
  have hvol' (e : ℝ) (he : 0 < e) := hφ.tendsto_atTop.eventually (hvol e he)
  exact H.trans (upper_volume_one G C L' hv hs hn' hvol' u (fun j ↦ large (φ j)) J hsize)

theorem twoDeletion_of_records (g : ℕ → GraphPoint) (c : ∀ j, (g j).V → I)
    (L : PartLimits (v:=v) g c)
    (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (large : ∀ j, 2 < (g j).n) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (g j) 4 (ε j))
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((g j).n:ℝ)*
        ((∑ i, v i*Real.log (v i))-e)) ≤ (g j).vol)
    (hfix : ∀ i, deletionMultiplier (largeMass t p) (smallMass t p) (v i) = v i) :
    PairDeletionCheck (fun j ↦ (g j).graph) c v := by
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
  have hz₁ : Tendsto (fun j ↦ (closedNondegree (G j).graph (u j):ℝ)/(G j).n) atTop (𝓝 (v i)) := by
    simpa only [point_nondegree_eq] using hz
  have hz₂ : Tendsto (fun j ↦ (closedNondegree (G j).graph (w' j).val:ℝ)/(G j).n) atTop (𝓝 (v i)) := by
    simpa only [point_nondegree_eq] using hz'
  have H := point_record_volume_two G u hg w' hg' (ε ∘ φ) (he.comp hφ.tendsto_atTop)
    (fun j ↦ hr (φ j)) h ht hl hu hnR hp' hz₁ hz₂
  rw [hfix i, ← sq] at H
  have L' : PartLimits (v:=v) G C :=
    ⟨fun l ↦ (L.1 l).comp hφ.tendsto_atTop,L.2.comp hφ.tendsto_atTop⟩
  have hvol' (e : ℝ) (he : 0 < e) := hφ.tendsto_atTop.eventually (hvol e he)
  obtain ⟨η,hη,hη'⟩ := hsize
  have hsz (l : I) (hl : l ∉ ({i}:Finset I)) : ∃ η > 0, ∀ᶠ j in atTop,
      η ≤ ((pairNeighbors (G j).graph (C j) (u j) (w' j).val l).card:ℝ)/(G j).n := by
    refine ⟨η,hη,?_⟩
    filter_upwards [hη'] with j hj
    have H : (0:ℝ) < (G j).n := by exact_mod_cast (Fintype.card_pos (α:=(G j).V))
    exact (le_div_iff₀ H).mpr (hj l (by simpa using hl))
  have U := upper_volume_two G C L' hv hs hn' hvol' u hg w' hg' edge {i} hsz
  rw [Finset.sum_singleton] at U
  exact H.trans U

#print axioms oneDeletion_of_records
#print axioms twoDeletion_of_records
end
end KiwiLean.P6b
