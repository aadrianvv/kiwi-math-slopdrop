import KiwiLean.R398.OuterFaceInteriors

/-! Six-cell star accounting. If two exterior cells were separated
on both cyclic arcs by a present primal ray, a loop through just
those two rays would give the exterior component two different
winding numbers. This rules out a split exterior sector at any
vertex of a graph connected after deletion. -/

namespace KiwiLean.R404.Triangular

open Set Relation
open scoped Classical
noncomputable section

namespace DartLoop

theorem flux_reverse (L : DartLoop) (x y : Site) : L.flux y x = -L.flux x y := by
  unfold flux
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    unfold directedFlux
    rw [@and_comm (L.vertex i.castSucc=y),@and_comm (L.vertex i.succ=y)]
    ring

end DartLoop

namespace PlaneCell

def star (q : Site) : Fin 6 → PlaneCell :=
  ![lower q.1 q.2,upper (q.1-1) q.2,lower (q.1-1) q.2,
    upper (q.1-1) (q.2-1),lower q.1 (q.2-1),upper q.1 (q.2-1)]

def starRay (q : Site) : Fin 6 → Site :=
  ![(q.1,q.2+1),(q.1-1,q.2+1),(q.1-1,q.2),(q.1,q.2-1),(q.1+1,q.2-1),(q.1+1,q.2)]

theorem adjacent_starRay (q : Site) (i : Fin 6) : adjacent q (starRay q i) := by
  fin_cases i <;> simp [starRay,adjacent]

theorem starRay_injective (q : Site) : Function.Injective (starRay q) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [starRay] at h ⊢ <;> omega

theorem winding_jump_star (L : DartLoop) (q : Site) (i : Fin 6) :
    winding L (star q (i+1)) - winding L (star q i) = -L.flux q (starRay q i) := by
  rcases q with ⟨a,b⟩
  fin_cases i
  · change L.upperWinding (a-1) b - L.lowerWinding a b = -L.flux (a,b) (a,b+1)
    linarith [L.winding_jump_vertical a b]
  · change L.lowerWinding (a-1) b - L.upperWinding (a-1) b = -L.flux (a,b) (a-1,b+1)
    have h := L.winding_jump_diagonal (a-1) b
    rw [sub_add_cancel] at h
    linarith
  · change L.upperWinding (a-1) (b-1) - L.lowerWinding (a-1) b = -L.flux (a,b) (a-1,b)
    have h := L.winding_jump_horizontal (a-1) b
    rw [sub_add_cancel,L.flux_reverse (a,b) (a-1,b)] at h
    linarith
  · change L.lowerWinding a (b-1) - L.upperWinding (a-1) (b-1) = -L.flux (a,b) (a,b-1)
    have h := L.winding_jump_vertical a (b-1)
    rw [sub_add_cancel,L.flux_reverse (a,b) (a,b-1)] at h
    linarith
  · change L.upperWinding a (b-1) - L.lowerWinding a (b-1) = -L.flux (a,b) (a+1,b-1)
    have h := L.winding_jump_diagonal a (b-1)
    rw [sub_add_cancel,L.flux_reverse (a,b) (a+1,b-1)] at h
    exact h
  · change L.lowerWinding a b - L.upperWinding a (b-1) = -L.flux (a,b) (a+1,b)
    exact L.winding_jump_horizontal a b

def idx (j : ℕ) : Fin 6 := ⟨j%6,Nat.mod_lt _ (by decide)⟩

private theorem idx_succ (j : ℕ) : idx (j+1) = idx j + 1 := by
  apply Fin.ext
  exact (Nat.add_mod j 1 6).trans (by rfl)

theorem idx_val (i : Fin 6) : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem interval_winding (L : DartLoop) (q : Site) {i j : ℕ} (hij : i ≤ j) :
    winding L (star q (idx j)) - winding L (star q (idx i)) =
      -∑ k ∈ Finset.Ico i j, L.flux q (starRay q (idx k)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top hj,idx_succ]
    linarith [winding_jump_star L q (idx j)]

/-- A pair of exterior cells cannot have one present primal ray in
each of the two arcs between them. The interval passes from `i` to
`j` in the displayed cyclic order. -/
theorem exterior_cells_no_split {U : Set Site} (conn : ConnectedAfterDeletion U)
    {z q : Site} {r : ℕ} (hq : q ∈ U) {i j s t : Fin 6} (hij : i ≤ j)
    (hi : exteriorCell U z r (star q i)) (hj : exteriorCell U z r (star q j))
    (hs : i ≤ s ∧ s < j) (ht : ¬(i ≤ t ∧ t < j))
    (hsV : starRay q s ∈ U) (htV : starRay q t ∈ U) : False := by
  have as := adjacent_starRay q s
  have htAdj := adjacent_starRay q t
  obtain ⟨L,hL,hF⟩ := DartLoop.of_path_around_star as htAdj hq
    (conn q (starRay q s) ⟨hsV,(adjacent_ne as).symm⟩
      (starRay q t) ⟨htV,(adjacent_ne htAdj).symm⟩)
  have he : JoinedIn (latticeGraphTrace U)ᶜ (star q i).barycenter (star q j).barycenter :=
    hi.symm.trans hj
  have hf := he.mono (compl_subset_compl.mpr (L.trace_subset_graphTrace hL))
  have hw := planarWinding_eq_of_joined hf
  rw [planarWinding_eq_on_cell hf.source_mem (strictRegion_subset_region _ (barycenter_strict _)),
    planarWinding_eq_on_cell hf.target_mem (strictRegion_subset_region _ (barycenter_strict _))] at hw
  have hsI : s.val ∈ Finset.Ico i.val j.val := Finset.mem_Ico.mpr hs
  have htI : t.val ∉ Finset.Ico i.val j.val := fun h => ht (show i.val ≤ t.val ∧ t.val < j.val from Finset.mem_Ico.mp h)
  have H (k : ℕ) (hk : k ∈ Finset.Ico i.val j.val) (v : Fin 6) :
      starRay q (idx k) = starRay q v ↔ k = v.val := by
    have hlt : k < 6 := (Finset.mem_Ico.mp hk).2.trans j.isLt
    constructor
    · intro he'
      simpa [idx,Nat.mod_eq_of_lt hlt] using congrArg Fin.val (starRay_injective q he')
    · rintro rfl
      rw [idx_val]
  have sumS : ∑ k ∈ Finset.Ico i.val j.val, DartLoop.mark (starRay q (idx k) = starRay q s) = 1 := by
    rw [Finset.sum_eq_single s.val]
    · simp [idx_val,DartLoop.mark]
    · intro k hk hks
      simp [DartLoop.mark,H k hk s,hks]
    · intro hn; exact (hn hsI).elim
  have sumT : ∑ k ∈ Finset.Ico i.val j.val, DartLoop.mark (starRay q (idx k) = starRay q t) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have ne : k ≠ t.val := fun h => htI (h ▸ hk)
    simp [DartLoop.mark,H k hk t,ne]
  have hW := interval_winding L q (show i.val ≤ j.val from hij)
  simp_rw [idx_val,hF,Finset.sum_sub_distrib,sumS,sumT] at hW
  omega

end PlaneCell

end
end KiwiLean.R404.Triangular
