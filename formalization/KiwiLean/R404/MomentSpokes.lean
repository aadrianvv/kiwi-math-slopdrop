import KiwiLean.R404.MomentPassage

/-! # Matching the four inner and outer sectors -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal.Splice
open Set MeasureTheory Filter GPSMarks ArmMenger Fan
open scoped ENNReal NNReal Topology Classical

variable {u v : Config} {r b s t : ℕ}

abbrev Rooted (u : Config) (s : ℕ) := Clock.Threads u {z | latticeDist 0 z=s}
abbrev root (A : Rooted u s) (n : Fin 4) := Clock.neighbor (A.direction n)

def clip (A : Rooted u s) (bp : 1 ≤ b) (bs : b < s) : Rooted u b := by
  refine ⟨A.direction,A.ordered,A.first,fun n => A.region n ∩ boxAround 0 b,?_,?_,?_⟩
  · intro j l ne;exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  · exact fun n _ h => A.colored n _ h.1
  intro n
  obtain ⟨z,far,W⟩ := A.reaches n
  exact walk_first_hit_radius_prefix W ((adjacent_latticeDist_le_one
    (Clock.neighbor_adjacent _)).trans bp)
      (fun near => bs.not_ge (far ▸ (show latticeDist 0 z ≤ b from near)))

theorem common_root {A : Rooted u s} {i j : Fin 4} {x : Site}
    (l : Walk (patchSites s u (c A i)) (root A i) x)
    (r : Walk (patchSites s u (c A j)) (root A j) x) : i = j := by
  have eq := l.target_mem.2.2.symm.trans r.target_mem.2.2
  exact by_contra fun ne => opposite_clusters A ne eq (l.trans (eq ▸ r.symm))

theorem prefix_link {A : Rooted u s} (F : Fan r s A) (rb : r+1 < b) (bs : b < s)
    (ok : safe u r b) (K : Fan r b (clip A (by omega) bs)) (i : Fin 4) :
    Walk (shellSites r s u (c A i)) (K.port i).entry (F.port i).entry := by
  obtain ⟨P,idP⟩ := truncate (F.port i) rb.le bs (fun {_} _ => rfl)
  obtain ⟨j,col,path⟩ := channels K P ok
  rw [idP] at path
  have route : Walk (patchSites s u (c A j)) (root A j) (F.port i).entry := by
    refine ((show Walk (patchSites b u (c A j)) (root A j) _ from K.rooted j).trans ?_).mono
      (patch_mono bs.le ..)
    change c A i = c A j at col
    rw [← col]
    exact path.symm.mono sdiff_subset
  have eq := common_root (F.rooted i) route
  subst j
  exact path.symm.mono (widen le_rfl bs.le (fun {_} _ => rfl) _)

theorem tail_fan {A : Rooted u s} (F : Fan r s A) (rb : r ≤ b) (bs : b+1 < s) :
    ∃ G : Fan b s A, ∀ i, Walk (shellSites r s u (c A i)) (F.port i).entry (G.port i).entry := by
  choose Q tip using fun i => tail (F.port i) rb bs
  have link (i) : Walk (shellSites r s u (c A i)) (F.port i).entry (Q i).entry := by
    apply (F.port i).trace.trans
    rw [← tip i]
    exact (Q i).trace.symm.mono (widen rb le_rfl (fun {_} _ => rfl) _)
  exact ⟨⟨Q,fun i => (F.rooted i).trans ((link i).mono sdiff_subset)⟩,link⟩

theorem spokes {A : Rooted u s} {V : Rooted v t}
    (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (same : EqOn u v (boxAround 0 r)ᶜ)
    (left : safe u r b) (right : safe u b s)
    (F : Fan r s A) (K : Fan r b (clip A (by omega) (by omega))) (H : Fan b t V) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ j, c V j = c A (σ j) ∧
      Walk (shellSites r s u (c V j)) (H.port j).entry (K.port (σ j)).entry := by
  obtain ⟨G,link⟩ := tail_fan F (by omega : r ≤ b) bs
  have outer (j : Fin 4) : ∃ i, c V j = c A i ∧
      Walk (shellSites r s u (c V j)) (H.port j).entry (K.port i).entry := by
    have off : EqOn v u (boxAround 0 b)ᶜ :=
      fun _ h => same.symm (fun m => h (Nat.le_trans m (by omega : r ≤ b)))
    obtain ⟨P,idP⟩ := truncate (H.port j) bs.le st off
    obtain ⟨i,col,path⟩ := channels G P right
    rw [idP] at path
    refine ⟨i,col,(path.mono (widen (by omega : r ≤ b) le_rfl (fun {_} _ => rfl) _)).trans ?_⟩
    change c V j = c A i at col
    change Walk (shellSites r s u (c V j)) _ _
    rw [col]
    exact (link i).symm.trans (prefix_link F rb (by omega) left K i).symm
  choose σ col win using outer
  have inj : Function.Injective σ := by
    have connect (j : Fin 4) :
        Walk (patchSites t v (c V j)) (root V j) (K.port (σ j)).entry :=
      (H.rooted j).trans ((win j).mono ((widen le_rfl st.le same _).trans sdiff_subset))
    intro i j eq
    have lead := connect i
    rw [eq] at lead
    exact common_root lead (connect j)
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),fun j => ⟨col j,win j⟩⟩

#print axioms spokes
end KiwiLean.R404.Triangular.GPSLocal.Splice
