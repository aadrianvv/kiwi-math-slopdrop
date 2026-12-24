import KiwiLean.R404.HexClip
import KiwiLean.R404.HexWires

/-! # Wiring four clipped arms to consecutive neighbours by a local recolouring -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Function ArmMenger
open scoped Classical

variable {R : ℕ} {ω : Config}

theorem Tail.src_inj (A : Tail R ω) : Injective A.src := by
  intro i j e
  by_contra ne
  obtain ⟨_,_,wi⟩ := A.path i
  obtain ⟨_,_,wj⟩ := A.path j
  exact Set.disjoint_left.mp (A.disjoint ne) wi.1 (e.symm ▸ wj.1)

theorem Tail.join (A : Tail R ω) (hr : 12 < R) :
    ∃ ν : Config, EqOn ω ν (boxAround 0 12)ᶜ ∧ Nonempty (Star R ν) := by
  obtain ⟨σ,V,dis,sub,w⟩ := init_wires A.src A.src_inj A.radius
  let U (i : Fin 4) := V i ∪ A.region (σ i)
  have cross (i j : Fin 4) (ne : i ≠ j) : Disjoint (V i) (A.region (σ j)) := by
    refine Set.disjoint_left.mpr fun q hq h => ?_
    have e := A.contact _ _ h (sub i hq).2.1
    exact Set.disjoint_left.mp (dis ne) hq (e.symm ▸ (w j).target_mem)
  have sep : Pairwise (Disjoint on U) := by
    intro i j ne
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dis ne,cross i j ne⟩,
       disjoint_union_right.mpr ⟨(cross j i ne.symm).symm,A.disjoint (σ.injective.ne ne)⟩⟩
  let col (i : Fin 4) := A.col (σ i)
  let ν : Config := fun q => if h : ∃ i, q ∈ V i then col h.choose else ω q
  have pure (i : Fin 4) (q : Site) (h : q ∈ U i) : ν q = col i := by
    unfold ν
    split
    · rename_i ht
      have e : ht.choose = i := by
        by_contra ne
        exact Set.disjoint_left.mp (sep ne) (Or.inl ht.choose_spec) h
      rw [e]
    · rename_i ht
      exact A.pure _ _ (h.resolve_left fun qi => ht ⟨i,qi⟩)
  let C (i : Fin 4) := {q | Walk (U i) (spoke i) q}
  have cu (i : Fin 4) : C i ⊆ U i := fun _ h => Walk.target_mem h
  refine ⟨ν,?_,⟨⟨col,?_,C,fun i j ne => (sep ne).mono (cu i) (cu j),?_,
    fun i q h => pure _ _ (cu i h),?_,?_,?_⟩⟩⟩
  · intro q hq
    have none : ¬∃ i, q ∈ V i := by
      rintro ⟨i,h⟩
      exact hq ((radius_box q).trans (sub i h).2.1)
    simp [ν,none]
  · intro c
    obtain ⟨i,j,ne,a,b⟩ := A.both c
    exact ⟨σ.symm i,σ.symm j,σ.symm.injective.ne ne,by simpa [col],by simpa [col]⟩
  · intro i q h
    rcases cu i h with v|v
    · refine ⟨(radius_box q).trans ((sub i v).2.1.trans hr.le),?_⟩
      rintro (eq : q = 0)
      have := (sub i v).1
      rw [eq] at this
      exact (lt_irrefl 0) this
    · exact A.inside _ v
  · intro i q h adj
    have low := radius_one adj
    rcases cu i h with v|v
    · exact (sub i v).2.2 low
    · have eq := A.contact _ _ v (by omega)
      rw [eq,A.radius] at low
      omega
  · intro i q h
    exact Walk.mono inter_subset_right ((show Walk (U i) (spoke i) q from h).restrict_of_component
      (V := C i) (fun _ hw => hw))
  · intro i
    obtain ⟨t,ht,tail⟩ := A.path (σ i)
    exact ⟨t,(Walk.mono subset_union_left (w i)).trans (Walk.mono subset_union_right tail),ht⟩

end KiwiLean.R404.Triangular.Switch
