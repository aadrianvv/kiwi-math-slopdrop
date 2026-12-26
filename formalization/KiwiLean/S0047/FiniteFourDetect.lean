import KiwiLean.S0047.FiniteTwinExtras
import KiwiLean.S0047.FiniteDoubleAnchor

/-! The off-diagonal letters in the column square of (3,1) detect (2,2). -/
namespace OAI.Saxl.ShortColumns.Four
noncomputable section
open scoped TensorProduct
open YoungDiagram OAI.UniversalTensorSquare
set_option maxHeartbeats 1500000

def hookPos (i : Fin 4) : (shape 1 2).cells :=
  ⟨(if i.val = 1 then 1 else 0,i.val-1),by
    rw [YoungDiagram.mem_cells,mem_shape]
    split <;>omega⟩

def squarePos (i : Fin 4) : (shape 2 0).cells :=
  ⟨(if i.val < 2 then 1 else 0,i.val%2),by
    rw [YoungDiagram.mem_cells,mem_shape]
    split <;>omega⟩

def s : Tableau 4 (shape 1 2) := Equiv.ofBijective hookPos (by
  refine (Fintype.bijective_iff_injective_and_card hookPos).mpr ⟨?_,?_⟩
  · intro i j h
    have inj : ∀ i j, (hookPos i).val = (hookPos j).val → i = j := by decide
    exact inj i j (congrArg Subtype.val h)
  · simpa using (Balance.short_card 1 2).symm)

def t : Tableau 4 (shape 2 0) := Equiv.ofBijective squarePos (by
  refine (Fintype.bijective_iff_injective_and_card squarePos).mpr ⟨?_,?_⟩
  · intro i j h
    have inj : ∀ i j, (squarePos i).val = (squarePos j).val → i = j := by decide
    exact inj i j (congrArg Subtype.val h)
  · simpa using (Balance.short_card 2 0).symm)

def swap : columnGroup s :=
  ⟨Equiv.swap 0 1,by intro i; fin_cases i <;> rfl⟩

lemma cases_swap (g : columnGroup s) : g.val = 1 ∨ g.val = swap.val := by
  have E (i : Fin 4) : (g.val i).val-1 = i.val-1 := g.property i
  have := E 0
  have := E 1
  have := E 2
  have := E 3
  have H := g.val.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  by_cases h : g.val 0 = 0
  · left
    ext i
    fin_cases i <;> simp only [Equiv.Perm.one_apply,Fin.reduceFinMk] <;>omega
  right
  apply Equiv.ext
  intro i
  fin_cases i
  · change g.val 0 = 1
    omega
  · change g.val 1 = 0
    omega
  · change g.val 2 = 2
    omega
  · change g.val 3 = 3
    omega

def a := rowWord s
def b := rowWord s ∘ swap.val

lemma hook_word : polytabloid s = Pi.single a 1 - Pi.single b (1:ℂ) := by
  classical
  have ne : a ≠ b := by
    intro h
    have e : (0:ℕ) = 1 := congrArg Fin.val (congrFun h 0)
    omega
  funext w
  rw [Pi.sub_apply,Pi.single_apply,Pi.single_apply]
  by_cases ha : w = a
  · subst w
    rw [ite_eq_left rfl,ite_eq_right ne,sub_zero]
    exact polytabloid_rowWord s
  rw [ite_eq_right ha]
  by_cases hb : w = b
  · subst w
    rw [ite_eq_left rfl,zero_sub]
    change polytabloid s (rowWord s ∘ swap.val) = -1
    rw [polytabloid_column_coeff,signC_def]
    simp [swap]
  rw [ite_eq_right hb,sub_zero]
  by_contra h
  obtain ⟨g,e⟩ := polytabloid_support s w h
  rcases cases_swap g with j|j
  · rw [j] at e
    exact ha e
  rw [j] at e
  exact hb e


def F (i : Fin ((shape 1 2).colLen 0 * (shape 1 2).colLen 0)) : Fin ((shape 2 0).colLen 0) :=
  ⟨if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then 0 else 1,by
    have E : 1 < (shape 2 0).colLen 0 := mem_iff_lt_colLen.mp (by rw [mem_shape];decide)
    split <;>omega⟩

def zeroLetter : Fin 4 → Fin ((shape 2 0).colLen 0) :=
  fun _ => ⟨0,mem_iff_lt_colLen.mp (by rw [mem_shape];decide)⟩

lemma square_zero : polytabloid t zeroLetter = 0 := by
  by_contra h
  obtain ⟨g,e⟩ := polytabloid_support t zeroLetter h
  have E := congrArg Fin.val (congrFun e (g.val.symm 0))
  rw [Function.comp_apply,Equiv.apply_symm_apply] at E
  change (0:ℕ) = 1 at E
  omega

lemma detection :
    ∃ G : Representation.IntertwiningMap (spechtRep t) (columnSquareCyclic s).toRepresentation,
      G ≠ 0 := by
  classical
  let L : Fin ((shape 2 0).colLen 0) → Fin ((shape 1 2).colLen 0 * (shape 1 2).colLen 0) → ℂ :=
    fun c i => if F i = c then 1 else 0
  apply specht_to_cyclic_of_pair t L (columnSquareWord s)
  rw [wordMap_pair_transpose]
  change dotProduct (polytabloid t) (letterLift F (columnSquareWord s)) ≠ 0
  have Z (u : Fin 4 → Fin ((shape 1 2).colLen 0)) : F ∘ mergeWords u u = zeroLetter := by
    funext j
    apply Fin.ext
    simp [F,mergeWords,zeroLetter]
  have E : F ∘ mergeWords a b = rowWord t := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,F,mergeWords,Equiv.symm_apply_apply]
    fin_cases j <;> rfl
  have D : F ∘ mergeWords b a = rowWord t := by
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,F,mergeWords,Equiv.symm_apply_apply]
    fin_cases j <;> rfl
  rw [columnSquareWord,hook_word,TensorProduct.sub_tmul,TensorProduct.tmul_sub,TensorProduct.tmul_sub]
  simp only [map_sub,wordTensor_single,letterLift_single,E,D,Z,dotProduct_sub,dotProduct_single,
    square_zero,polytabloid_rowWord]
  norm_num

theorem arbitrary (u : Tableau 4 (shape 1 2)) (v : Tableau 4 (shape 2 0)) :
    ∃ G : Representation.IntertwiningMap (spechtRep v) (columnSquareCyclic u).toRepresentation,
      G ≠ 0 := by
  have E : columnSquareCyclic u = columnSquareCyclic s := by
    unfold columnSquareCyclic columnSquareWord
    rw [polytabloid_move s u]
    exact (congrArg (cyclic _) (wordTensor_equivariant (tableauMove s u)
      (polytabloid s ⊗ₜ[ℂ] polytabloid s))).trans (cyclic_action_eq _ _ _)
  rw [E]
  change ∃ G : Representation.IntertwiningMap (spechtSub v).toRepresentation
    (columnSquareCyclic s).toRepresentation, G ≠ 0
  rw [spechtSub_tableau_independent v t]
  exact detection

lemma rows_even {μ : YoungDiagram} (v : Tableau 4 μ)
    (hp : RowParity 0 μ) (hd : μ.colLen 0 = 2) : μ = shape 2 0 := by
  have size : μ.card = 4 := by simpa using (Fintype.card_congr v).symm
  have rows : μ.rowLens = [μ.rowLen 0,μ.rowLen 1] := by
    unfold YoungDiagram.rowLens
    rw [hd];rfl
  have mass := μ.sum_rowLens_eq_card
  rw [size,rows] at mass
  simp only [List.sum_cons,List.sum_nil] at mass
  have pos : 0 < μ.rowLen 1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
  have := μ.rowLen_anti 0 1 (by decide)
  have parity : ∀ j, Even (μ.rowLen j) := hp
  obtain ⟨k,hk⟩ := parity 1
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change μ.rowLens = (shape 2 0).rowLens
  rw [rows,show μ.rowLen 0 = 2 by omega,show μ.rowLen 1 = 2 by omega]
  exact (rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ [2+0,2], 0 < i)).symm

#print axioms detection
#print axioms arbitrary
#print axioms rows_even
end
end OAI.Saxl.ShortColumns.Four
