module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalOptimalPartition
public import KiwiLean.SpeyerP2bcSupport.P2bActivityComplex

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Finite E]

omit [Finite E] in
theorem tropical_label_restrict (M : Matroid E) (w p : E→ℝ) {C : Set E} (hC : C⊆M.E)
    {i : E} (hi : i∈C) (hL : i∈tropicalLabel M w p) :
    i∈tropicalLabel (M ↾ C) w p := by
  refine ⟨by simpa only [restrict_ground_eq] using hi,?_⟩
  intro hn
  rw [M.restrict_closure_eq (fun _ h=>by simpa only [restrict_ground_eq] using h.1) hC] at hn
  have H : higherCoordinates (M ↾ C) w p i⊆higherCoordinates M w p i := by
    intro j hj
    exact ⟨hC (by simpa only [restrict_ground_eq] using hj.1),hj.2⟩
  exact hL.2 (M.closure_subset_closure H hn.1)

theorem baseScore_add_fun (s t : E→ℝ) (A : Set E) :
    baseScore (fun i=>s i+t i) A=baseScore s A+baseScore t A := by
  simp only [baseScore,Finset.sum_add_distrib]

theorem baseScore_partition (s : E→ℝ) {A C : Set E} (h : A⊆C) :
    baseScore s A+baseScore s (C\A)=baseScore s C := by
  let F := (Set.toFinite A).toFinset
  let G := (Set.toFinite C).toFinset
  have T : (Set.toFinite (C\A)).toFinset=G\F := by
    ext x; simp only [F,G,Finset.mem_sdiff,Set.Finite.mem_toFinset,mem_sdiff]
  have hs : F⊆G := fun _ hx=>(Set.Finite.mem_toFinset _).mpr (h ((Set.Finite.mem_toFinset _).mp hx))
  unfold baseScore
  rw [T,add_comm]
  exact Finset.sum_sdiff hs

theorem two_baseScores_linearize (w₁ w₂ p : E→ℝ) {A C : Set E} (h : A⊆C) :
    baseScore (fun i=>p i+w₁ i) A+baseScore (fun i=>p i+w₂ i) (C\A) =
      baseScore (fun i=>p i+w₂ i) C+baseScore (fun i=>w₁ i-w₂ i) A := by
  have hEq : (fun i=>p i+w₁ i)=(fun i=>(p i+w₂ i)+(w₁ i-w₂ i)) := by funext i; ring
  nth_rw 1 [hEq]
  rw [baseScore_add_fun]
  linarith [baseScore_partition (fun i=>p i+w₂ i) h]

theorem realized_basis_activity_color (M : Matroid E) (hNL : ∀ i∈M.E,M.IsNonloop i)
    (w₁ w₂ p : E→ℝ) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) {B : Set E}
    (hB : (diagonalDilworth M hNL).IsBase B)
    (hdouble : B⊆tropicalLabel M w₁ p∩tropicalLabel M w₂ p)
    {e : E} (he : e∈M.E) (heB : e∉B)
    (hefull : e∈tropicalLabel M w₁ p∪tropicalLabel M w₂ p) :
    e∈tropicalLabel M w₁ p ↔ e∈initialDecomposition M (baseScore (fun i=>w₁ i-w₂ i))
        ((diagonalDilworth M hNL).fundCircuit e B) := by
  let D := diagonalDilworth M hNL
  let C := D.fundCircuit e B
  let N := M ↾ C
  have HC : D.IsCircuit C := hB.fundCircuit_isCircuit he heB
  have Cg : C⊆M.E := HC.subset_ground
  have eC : e∈C := D.mem_fundCircuit _ _
  have Cs : C\{e}⊆B := by
    change D.fundCircuit e B\{e}⊆B
    rw [D.fundCircuit_sdiff_eq_inter heB]
    exact inter_subset_right
  have ng : N.E=C := restrict_ground_eq
  have rN : zRank N N.E=zRank M C := by rw [zRank,zRank,eRk_ground]; rfl
  have hCt : zCard N.E=2*zRank N N.E := by rw [rN,ng]; exact diagonal_circuit_count M hNL HC
  have sub₁ : N.E\{e}⊆tropicalLabel N w₁ p := by
    rw [ng]
    intro i hi
    exact tropical_label_restrict M w₁ p Cg hi.1 (hdouble (Cs hi)).1
  have sub₂ : N.E\{e}⊆tropicalLabel N w₂ p := by
    rw [ng]
    intro i hi
    exact tropical_label_restrict M w₂ p Cg hi.1 (hdouble (Cs hi)).2
  have excl : ¬(e∈tropicalLabel N w₁ p ∧ e∈tropicalLabel N w₂ p) := by
    intro h
    have H : N.E⊆tropicalLabel N w₁ p∩tropicalLabel N w₂ p := by
      intro i hi
      by_cases eq : i=e
      · exact eq.symm ▸ h
      · exact ⟨sub₁ ⟨hi,eq⟩,sub₂ ⟨hi,eq⟩⟩
    have J := tropical_double_is_dilworth_independent N w₁ w₂ p hgen
    have Q := J.2 N.E H (show N.E.Nonempty from ⟨e,ng.symm ▸ eC⟩)
    omega
  let first : Bool := decide (e∈tropicalLabel M w₁ p)
  have f₁ (h : first=true) : e∈tropicalLabel N w₁ p :=
    tropical_label_restrict M w₁ p Cg eC (of_decide_eq_true h)
  have f₂ (h : first=false) : e∈tropicalLabel N w₂ p := by
    have n : e∉tropicalLabel M w₁ p := of_decide_eq_false h
    exact tropical_label_restrict M w₂ p Cg eC (hefull.resolve_left n)
  obtain ⟨X,Y,hX,hY,hXY,hU,hoptX,hoptY⟩ :=
    circuit_label_partition_optimal N w₁ w₂ p hgen hCt sub₁ sub₂ first f₁ f₂
  let A := initialDecomposition M (baseScore (fun i=>w₁ i-w₂ i)) C
  have Adata : circuitDecomposition M C A ∧ ∀ S,circuitDecomposition M C S →
      baseScore (fun i=>w₁ i-w₂ i) S≤baseScore (fun i=>w₁ i-w₂ i) A :=
    initialDecomposition_spec M _ (circuitDecomposition_nonempty M hNL HC)
  have hAb : N.IsBase A := Adata.1.1.restrict_isBase
  have hCb : N.IsBase (C\A) := Adata.1.2.restrict_isBase
  have hXX : M.IsBasis X C := (isBase_restrict_iff).mp hX
  have hYY : M.IsBasis Y C := (isBase_restrict_iff).mp hY
  have hYeq : C\X=Y := by rw [←ng,←hU,union_sdiff_cancel_left hXY.inter_eq.subset]
  have ha := Adata.2 X ⟨hXX,hYeq.symm ▸ hYY⟩
  have LinA := two_baseScores_linearize w₁ w₂ p Adata.1.1.subset
  have LinX := two_baseScores_linearize w₁ w₂ p hXX.subset
  rw [hYeq] at LinX
  have u₁ := hoptX A hAb
  have u₂ := hoptY (C\A) hCb
  have ax : baseScore (fun i=>p i+w₁ i) A=baseScore (fun i=>p i+w₁ i) X := by linarith
  have ay : baseScore (fun i=>p i+w₂ i) (C\A)=baseScore (fun i=>p i+w₂ i) Y := by linarith
  have ox U (hU : N.IsBase U) := (hoptX U hU).trans_eq ax.symm
  have oy U (hU : N.IsBase U) := (hoptY U hU).trans_eq ay.symm
  change _ ↔ e∈A
  constructor
  · intro l
    by_contra hn
    have bad := tropical_label_of_optimal_base N w₂ p hCb oy (show e∈C\A from ⟨eC,hn⟩)
    exact excl ⟨tropical_label_restrict M w₁ p Cg eC l,bad⟩
  · intro ha'
    rcases hefull with h|h
    · exact h
    · exact False.elim (excl ⟨tropical_label_of_optimal_base N w₁ p hAb ox ha',
        tropical_label_restrict M w₂ p Cg eC h⟩)

#print axioms realized_basis_activity_color
end KiwiLean.Speyer.Structure.Penultimate
