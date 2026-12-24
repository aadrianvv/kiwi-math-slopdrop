module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators ENat

variable {E : Type*} [Finite E]

noncomputable def baseScore (w : E→ℝ) (B : Set E) : ℝ :=
  ∑ e∈(Set.toFinite B).toFinset,w e

theorem finite_base_score_prior (w : E→ℝ) {B : Set E} {e : E} (he : e∈B) :
    baseScore w (B\{e})+w e=baseScore w B := by
  let S := (Set.toFinite B).toFinset
  have E₀ : (Set.toFinite (B\{e})).toFinset=S.erase e := by ext i; simp [S,and_comm]
  unfold baseScore
  rw [E₀]
  exact Finset.sum_erase_add _ _ ((Set.Finite.mem_toFinset _).mpr he)

theorem finite_base_score_add (w : E→ℝ) {B : Set E} {e : E} (he : e∉B) :
    baseScore w (insert e B)=baseScore w B+w e := by
  have h := finite_base_score_prior w (mem_insert e B)
  rw [insert_sdiff_self_of_notMem he] at h
  exact h.symm

theorem fundCircuit_exchange_base (M : Matroid E) {B : Set E} (hb : M.IsBase B)
    {i j : E} (hi : i∈M.E) (hiB : i∉B) (hj : j∈B) (hjC : j∈M.fundCircuit i B) :
    M.IsBase (insert i (B\{j})) := by
  have K := (hb.indep.mem_fundCircuit_iff (hb.closure_eq.symm ▸ hi) hiB).mp hjC
  have hij : i≠j := fun h=>hiB (h.symm ▸ hj)
  rw [←insert_sdiff_singleton_comm hij] at K
  apply K.isBase_of_eRk_ge (Set.toFinite _)
  rw [K.eRk_eq_encard,←hb.encard_eq_eRank,
    encard_insert_of_notMem (fun h=>hiB h.1)]
  exact le_of_eq (encard_sdiff_singleton_add_one hj).symm

theorem tropical_label_of_optimal_base (M : Matroid E) (w p : E→ℝ) {B : Set E}
    (hB : M.IsBase B) (hmax : ∀ A,M.IsBase A→baseScore (fun i=>p i+w i) A≤baseScore (fun i=>p i+w i) B)
    {i : E} (hi : i∈B) :
    i∈tropicalLabel M w p := by
  refine ⟨hB.subset_ground hi,?_⟩
  intro hc
  let H := higherCoordinates M w p i
  have hI : i∉M.closure (B\{i}) := by
    intro hh
    have H₀ := hB.indep.notMem_closure_sdiff_of_mem hi
    exact H₀ hh
  have hn : ¬H⊆M.closure (B\{i}) := by
    intro q
    have C := M.closure_subset_closure q hc
    rw [Matroid.closure_closure] at C
    exact hI C
  obtain ⟨j,hj,hjC⟩ := not_subset.mp hn
  have nj : j∉B := by
    intro hjB
    have eq : j≠i := by intro e; subst j; exact (lt_irrefl _) hj.2
    exact hjC (M.mem_closure_of_mem ⟨hjB,eq⟩ (sdiff_subset.trans hB.subset_ground))
  have ni : i≠j := fun e=>nj (e ▸ hi)
  have hc' : j∈M.closure (insert i (B\{i})) := by rw [insert_sdiff_singleton,insert_eq_of_mem hi,hB.closure_eq]; exact hj.1
  have H := (M.closure_exchange (show j∈M.closure (insert i (B\{i}))\M.closure (B\{i}) from ⟨hc',hjC⟩)).1
  have H' : i∈M.closure (insert j B\{i}) := by rwa [←insert_sdiff_singleton_comm ni.symm]
  have hb' : M.IsBase (insert j (B\{i})) := by
    rw [insert_sdiff_singleton_comm ni.symm]
    exact hB.isBase_insert_sdiff_of_mem_closure H' (mem_insert_of_mem _ hi)
  let W := fun x=>p x+w x
  have h := hmax _ hb'
  change baseScore W (insert j (B\{i}))≤baseScore W B at h
  rw [finite_base_score_add W (fun h=>nj h.1)] at h
  have S := finite_base_score_prior W hi
  have hh : W i < W j := hj.2
  linarith

theorem optimal_base_containing_tropical_label (M : Matroid E) (w p : E→ℝ) {B : Set E}
    (hB : M.IsBase B) (hmax : ∀ A,M.IsBase A→baseScore (fun i=>p i+w i) A≤baseScore (fun i=>p i+w i) B)
    {i : E} (hi : i∈tropicalLabel M w p) :
    ∃ B', M.IsBase B' ∧ i∈B' ∧
      baseScore (fun j=>p j+w j) B'=baseScore (fun j=>p j+w j) B := by
  by_cases h : i∈B
  · exact ⟨B,hB,h,rfl⟩
  let C := M.fundCircuit i B
  have hC : M.IsCircuit C := hB.fundCircuit_isCircuit hi.1 h
  have hiC : i∈C := M.mem_fundCircuit _ _
  have hn : ¬C\{i}⊆higherCoordinates M w p i := fun hs =>
    hi.2 (M.closure_subset_closure hs (hC.mem_closure_sdiff_singleton_of_mem hiC))
  obtain ⟨j,hj,jn⟩ := not_subset.mp hn
  have hjB : j∈B := (M.fundCircuit_sdiff_eq_inter h ▸ hj : j∈C∩B).2
  have hle : p j+w j≤p i+w i := by
    by_contra! h
    exact jn ⟨hB.subset_ground hjB,h⟩
  have H := fundCircuit_exchange_base M hB hi.1 h hjB hj.1
  refine ⟨_,H,mem_insert _ _,le_antisymm (hmax _ H) ?_⟩
  rw [finite_base_score_add _ (fun h'=>h h'.1),←finite_base_score_prior (fun j=>p j+w j) hjB]
  linarith

#print axioms tropical_label_of_optimal_base
#print axioms optimal_base_containing_tropical_label
end KiwiLean.Speyer.Structure.Penultimate
