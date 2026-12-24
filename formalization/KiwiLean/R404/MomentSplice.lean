import KiwiLean.R404.MomentSpokes
import KiwiLean.R404.Dec23GPSPairFirePrice

/-! # A four-arm event can be extended from exterior wildcard data -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal.Splice
open Set MeasureTheory Filter GPSMarks ArmMenger Fan
open scoped ENNReal NNReal Topology Classical

variable {u v : Config} {r b s t : ℕ}

def clusterAt (A : Rooted u s) (i : Fin 4) (x : Site) :=
  Walk (patchSites s u (c A i)) (root A i) x

def joint (b : ℕ) (A : Rooted u s) (V : Rooted v t) (i j : Fin 4) : Set Site :=
  {z | (z ∈ boxAround 0 b → clusterAt A i z) ∧ (z ∉ boxAround 0 b → clusterAt V j z)}

theorem joint_disjoint (A : Rooted u s) (V : Rooted v t) {i j k l : Fin 4}
    (inside : i ≠ k) (outside : j ≠ l) :
    Disjoint (joint b A V i j) (joint b A V k l) := by
  apply disjoint_left.mpr
  intro z x y
  by_cases h : z ∈ boxAround 0 b
  · exact inside (common_root (x.1 h) (y.1 h))
  exact outside (common_root (x.2 h) (y.2 h))

theorem joint_good {A : Rooted u s} {V : Rooted v t}
    (rb : r ≤ b) (st : s ≤ t) (same : EqOn u v (boxAround 0 r)ᶜ)
    {i j : Fin 4} (eq : c V j = c A i) :
    joint b A V i j ⊆ patchSites t u (c A i) := by
  intro z h
  by_cases inside : z ∈ boxAround 0 b
  · exact patch_mono st _ _ (Walk.target_mem (h.1 inside))
  have k := Walk.target_mem (h.2 inside)
  have out : z ∉ boxAround 0 r := fun hz => inside (Nat.le_trans hz rb)
  exact ⟨k.1,k.2.1,(same out).trans (k.2.2.trans eq)⟩

theorem joint_walk {A : Rooted u s} {V : Rooted v t}
    (bs : b ≤ s) (st : s ≤ t) (same : EqOn u v (boxAround 0 r)ᶜ)
    {i j : Fin 4} (eq : c V j = c A i) (H : Fan b t V) {x : Site}
    (inside : Walk (patchSites b u (c A i)) (root A i) x)
    (link : Walk (shellSites r s u (c V j)) (H.port j).entry x) :
    Walk (joint b A V i j) (root A i) (H.port j).tip := by
  have p : Walk (joint b A V i j) (root A i) x := by
    refine (inside.restrict_of_component (V:=joint b A V i j) ?_).mono inter_subset_right
    intro z path
    exact ⟨fun _ => path.mono (patch_mono bs ..),fun h => (h path.target_mem.1).elim⟩
  have m : Walk (joint b A V i j) (H.port j).entry x := by
    refine (link.restrict_of_component (V:=joint b A V i j) ?_).mono inter_subset_right
    intro z path
    constructor
    · intro _
      have bridge := link.symm.trans path
      rw [eq] at bridge
      exact (inside.mono (patch_mono bs ..)).trans (bridge.mono sdiff_subset)
    intro _
    exact (H.rooted j).trans (path.mono ((widen le_rfl st same _).trans sdiff_subset))
  have q : Walk (joint b A V i j) (H.port j).entry (H.port j).tip := by
    refine ((H.port j).trace.restrict_of_component (V:=joint b A V i j) ?_).mono inter_subset_right
    intro z path
    exact ⟨fun h => (path.target_mem.2 h).elim,
      fun _ => (H.rooted j).trans (path.mono sdiff_subset)⟩
  exact p.trans (m.symm.trans q)

theorem extend_arms (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (same : EqOn u v (boxAround 0 r)ᶜ)
    (left : safe u r b) (right : safe u b s)
    (inner : physicalArms 0 s u) (outer : physicalArms 0 t v) :
    physicalArms 0 t u := by
  obtain ⟨A,loc⟩ := (at_origin ..).mp inner
  obtain ⟨V,loc'⟩ := (at_origin ..).mp outer
  obtain ⟨F⟩ := make_fan (by omega : r+1 < s) A loc
  obtain ⟨H⟩ := make_fan (by omega : b+1 < t) V loc'
  obtain ⟨K⟩ := make_fan rb (clip A (by omega) (by omega)) (fun _ => inter_subset_right)
  obtain ⟨σ,link⟩ := spokes rb bs st same left right F K H
  have match' (i) : c V (σ.symm i) = c A i ∧
      Walk (shellSites r s u (c V (σ.symm i))) (H.port (σ.symm i)).entry (K.port i).entry := by
    obtain ⟨eq,w⟩ := link (σ.symm i)
    rw [σ.apply_symm_apply] at eq w
    exact ⟨eq,w⟩
  have good (i) := joint_good (by omega : r ≤ b) st.le same (match' i).1
  apply (at_origin ..).mpr
  refine ⟨⟨A.direction,A.ordered,A.first,fun i => joint b A V i (σ.symm i),
    fun _ _ ne => joint_disjoint A V ne (σ.symm.injective.ne ne),
    fun i _ h => (good i h).2,?_⟩,fun i _ h => (good i h).1⟩
  intro i
  exact ⟨(H.port (σ.symm i)).tip,(H.port (σ.symm i)).far,
    joint_walk (by omega) st.le same (match' i).1 H (K.rooted i) (match' i).2⟩

theorem frozen_extension (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (left : safe u r b) (right : safe u b s) (inner : physicalArms 0 s u) :
    physicalArms 0 t u ↔ u ∈ frozen 0 r t := by
  constructor
  · exact fun h => ⟨u,fun _ _ bad => (bad rfl).elim,h⟩
  rintro ⟨v,f,outer⟩
  exact extend_arms rb bs st (fun z hz => by
    by_contra ne;exact Bool.false_ne_true (f z hz (Ne.symm ne))) left right inner outer

#print axioms frozen_extension
end KiwiLean.R404.Triangular.GPSLocal.Splice
