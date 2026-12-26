import KiwiLean.S0047.FiniteTripleLayout

/-! Arbitrary lower bands, padded with empty columns, and cut inequalities for the upper colours. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


def pad (r b : List ℕ) := b ++ List.replicate (r.length - b.length) 0

def bottom (r b : List ℕ) (j : Fin r.length) := (pad r b)[j.val]!

theorem bottom_list {r b : List ℕ} (le : b.length ≤ r.length) :
    List.ofFn (bottom r b) = pad r b := by
  have E : (pad r b).length = r.length := by simp [pad];omega
  apply List.ext_getElem
  · rw [List.length_ofFn,E]
  intro j hj hj'
  rw [List.getElem_ofFn]
  exact getElem!_pos (pad r b) j hj'

theorem bottom_layout {r b : List ℕ} (le : b.length ≤ r.length) :
    layout (bottom r b) = columnShape b := by
  unfold layout
  rw [bottom_list le]
  apply eq_of_rows
  intro j
  simp [pad,columnShape_rowLen,List.countP_replicate]

def Slots (ds b r : List ℕ) : Prop :=
  b.length ≤ r.length ∧ (∀ j, bottom r b j ≤ r.get j) ∧
  ∀ t ∈ List.range (ds.length+1), exactCutBound ds t ≤
      ∑ j, min (r.get j - bottom r b j) t

instance (ds b r : List ℕ) : Decidable (Slots ds b r) := by unfold Slots;infer_instance

theorem transfer_layout {μ : YoungDiagram} {i : Fin 55} {ds l r : List ℕ} {a : ℕ}
    (size : ds.sum + (a+l.sum) = i.val+10)
    (real : ∀ {w : ℕ} {L : Fin w → ℕ}, layout L = columnShape (a::l) →
      ∀ V : ℕ → Fin w → ℕ, (∀ j k, V j k ≤ 1) → Counts V 0 ds →
      Both (finiteSource i) (layout (fun j => blockLoad V 0 ds.length j+L j)).transpose)
    (area : μ.card = i.val+10) (rows : μ.rowLens = r)
    (test : Slots ds (a::l) r) : Both (finiteSource i) μ := by
  obtain ⟨le,capOK,pass⟩ := test
  let cap := r.get
  let B := bottom r (a::l)
  let z := fun j => cap j-B j
  have capList : List.ofFn cap = μ.rowLens := by rw [rows];exact List.ofFn_get r
  have massC : (∑j,cap j)=μ.card := by rw [←List.sum_ofFn,capList,sum_rowLens_eq_card]
  have massB : (∑j,B j)=a+l.sum := by
    rw [←List.sum_ofFn,bottom_list le]
    simp [pad,List.sum_replicate]
  have added : (∑j,z j)+(∑j,B j)=∑j,cap j := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel (capOK j)
  have total : (∑j,z j) = ds.sum := by omega
  have rank (Q : Finset (Fin ds.length)) : (∑i∈Q,ds.get i) ≤ ∑j,min (z j) Q.card := by
    have H := card_le_univ Q
    rw [Fintype.card_fin] at H
    exact (subset_exact_cut_bound ds Q).trans (pass _ (List.mem_range.mpr (by omega)))
  obtain ⟨V,bits,H,all⟩ := exact_slot_colours z ds total.symm rank
  have why := real (bottom_layout le) V bits H
  have eq : (fun j => blockLoad V 0 ds.length j+B j) = cap := by
    funext j
    rw [all]
    exact Nat.sub_add_cancel (capOK j)
  have E : layout cap = μ.transpose := by
    unfold layout
    rw [←original_columns μ.transpose,transpose_transpose]
    exact congrArg columnShape capList
  change Both _ (layout (fun j => blockLoad V 0 ds.length j+B j)).transpose at why
  rwa [eq,E,transpose_transpose] at why

theorem Band.transfer {μ : YoungDiagram} {i : Fin 55} {ds l r : List ℕ} {a : ℕ}
    (good : Band i ds a l) (area : μ.card = i.val+10) (rows : μ.rowLens = r)
    (test : Slots ds (a::l) r) : Both (finiteSource i) μ :=
  transfer_layout good.size good.realize area rows test

#print axioms Band.transfer

end
end KiwiLean.S0047.FiniteCore.TripleCap
