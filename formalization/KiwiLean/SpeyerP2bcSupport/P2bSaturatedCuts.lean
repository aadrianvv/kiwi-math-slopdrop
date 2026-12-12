module

public import KiwiLean.SpeyerP2bcSupport.P2bOptimalCut

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators ENat

variable {E : Type} [Finite E]

theorem optimal_base_exists (M : Matroid E) (s : E→ℝ) :
    ∃ B, M.IsBase B ∧ ∀ A,M.IsBase A→baseScore s A≤baseScore s B := by
  let F := (Set.toFinite {B | M.IsBase B}).toFinset
  obtain ⟨B,hB,h⟩ := Finset.exists_max_image F (baseScore s)
    (by simpa only [F,Set.Finite.toFinset_nonempty] using (show {B | M.IsBase B}.Nonempty from M.exists_isBase))
  exact ⟨B,(Set.Finite.mem_toFinset _).mp hB,fun A hA=>h A ((Set.Finite.mem_toFinset _).mpr hA)⟩

theorem score_eq_sum_levels (s : E→ℝ) {B : Set E} (h : InjOn s B) :
    baseScore s B=∑ x∈(Set.toFinite (s '' B)).toFinset,x := by
  classical
  have H : (Set.toFinite (s '' B)).toFinset=((Set.toFinite B).toFinset).image s := by
    ext x
    simp only [Set.Finite.mem_toFinset,Finset.mem_image,Set.mem_image]
  rw [H,Finset.sum_image]
  · rfl
  · intro a ha b hb
    exact h ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)

omit [Finite E] in
theorem card_base_to_rank (M : Matroid E) {B : Set E} (h : M.IsBase B) :
    zCard B=zRank M M.E := by
  simp only [zCard_ncard,zRank,eRk_ground,Set.ncard,←h.encard_eq_eRank]

theorem saturated_label_cuts (M : Matroid E) (w p : E→ℝ) {B : Set E}
    (hB : B⊆tropicalLabel M w p) (hsize : zCard ((fun i=>p i+w i) '' B)=zRank M M.E) (t : ℝ) :
    M.closure {i | i∈B ∧ t<p i+w i}=M.closure {i | i∈M.E ∧ t<p i+w i} := by
  let s := fun i=>p i+w i
  change zCard (s '' B)=zRank M M.E at hsize
  obtain ⟨U,hU,hmax⟩ := optimal_base_exists M s
  have sub : s '' B⊆s '' U := by
    rintro x ⟨i,hi,rfl⟩
    exact optimal_base_has_label_level M w p hU hmax (hB hi)
  have hu : zCard U=zRank M M.E := card_base_to_rank M hU
  have hcard : (s '' U).ncard≤U.ncard := Set.ncard_image_le (Set.toFinite U)
  have hle : (s '' U).ncard≤(s '' B).ncard := by
    simp only [zCard_ncard] at hu hsize
    omega
  have eq := Set.eq_of_subset_of_ncard_le sub hle (Set.toFinite (s '' U))
  have hUinj : InjOn s U := by
    apply Set.injOn_of_ncard_image_eq (hs:=Set.toFinite U)
    rw [←eq]
    simp only [zCard_ncard] at hu hsize
    omega
  obtain ⟨X,hXB,hX⟩ := exists_subset_bijOn B s
  have hxI := tropical_injective_labels_indep M w p (hXB.trans hB) hX.injOn
  have hxcard : zCard X=zRank M M.E := by
    rw [←hsize,←hX.image_eq]
    simp only [zCard_ncard,hX.injOn.ncard_image]
  have hxbase : M.IsBase X := by
    apply hxI.isBase_of_eRk_ge (Set.toFinite _)
    have hh := hxcard.trans hu.symm
    rw [zCard_ncard,zCard_ncard] at hh
    have Henc : U.encard=X.encard := by
      have hfiniteU := (Set.toFinite U).encard_lt_top.ne
      have hfiniteX := (Set.toFinite X).encard_lt_top.ne
      rw [←ENat.natCast_toNat_eq_self.mpr hfiniteU,←ENat.natCast_toNat_eq_self.mpr hfiniteX]
      exact congrArg (fun x : ℕ => (x : ℕ∞)) (show U.ncard=X.ncard from (Int.ofNat_inj.mp hh).symm)
    rw [←hU.encard_eq_eRank,hxI.eRk_eq_encard,Henc]
  have score : baseScore s X=baseScore s U := by
    rw [score_eq_sum_levels s hX.injOn,score_eq_sum_levels s hUinj]
    congr 1
    ext i
    simp only [Set.Finite.mem_toFinset,hX.image_eq,eq]
  have opt : ∀ A,M.IsBase A→baseScore s A≤baseScore s X := fun A hA=>score.symm ▸ hmax A hA
  have done := optimal_base_higher_cut_closure M s hxbase opt t
  apply subset_antisymm
  · apply M.closure_subset_closure
    intro i hi
    exact ⟨(hB hi.1).1,hi.2⟩
  · rw [←done]
    apply M.closure_subset_closure
    intro i hi
    exact ⟨hXB hi.1,hi.2⟩

#print axioms saturated_label_cuts
end KiwiLean.Speyer.Structure.Penultimate
