import KiwiLean.S0047.TransversalPairing
import OAI.RepresentationTheory.Saxl.DominatedSupport

/-! The geometric obstruction in the twisted-flip test is valid at every
self-conjugate source, not only the ordinary triangular staircase. An actual
nonzero sign-intertwiner pairing forces every label in a short source column
to land inside the first k opposite columns. This is the cross-allocation
vanishing half of the enlarged argument; no target-transpose rule is used. -/
namespace KiwiLean.S0047
open OAI.Saxl Finset
open scoped BigOperators
noncomputable section

def diagramBit (μ : YoungDiagram) (i j : Fin (μ.colLen 0)) : ℤ :=
  if j.val < μ.rowLen i.val then 1 else 0

private lemma square_bounds (μ : YoungDiagram) (self : μ.transpose=μ) (i : ℕ) :
    μ.rowLen i≤μ.colLen 0 := by
  have H:=YoungDiagram.colLen_transpose μ 0;rw [self] at H;rw [H]
  exact μ.rowLen_anti 0 i (Nat.zero_le i)

lemma diagramBit_row (μ : YoungDiagram) (self : μ.transpose=μ) (i : Fin (μ.colLen 0)) :
    ∑ j, diagramBit μ i j = (μ.rowLen i.val:ℤ) := by
  classical
  let e : {j : Fin (μ.colLen 0) // j.val < μ.rowLen i.val} ≃ Fin (μ.rowLen i.val) := {
    toFun := fun j => ⟨j.val.val,j.property⟩
    invFun := fun j => ⟨⟨j.val,lt_of_lt_of_le j.isLt (square_bounds μ self _)⟩,j.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have H := congrArg (fun z : ℕ => (z:ℤ)) (Fintype.card_congr e)
  simpa [diagramBit,Fintype.card_subtype,Finset.sum_boole] using H

lemma diagramBit_symm (μ : YoungDiagram) (self : μ.transpose=μ) (i j : Fin (μ.colLen 0)) :
    diagramBit μ i j=diagramBit μ j i := by
  have E : j.val<μ.rowLen i.val ↔ i.val<μ.rowLen j.val := by
    rw [←YoungDiagram.mem_iff_lt_rowLen,←YoungDiagram.mem_iff_lt_rowLen]
    exact (show (i.val,j.val)∈μ ↔ (i.val,j.val)∈μ.transpose from by rw [self]).trans YoungDiagram.mem_transpose
  unfold diagramBit;exact if_congr E rfl rfl

private lemma row_count {α : Type*} [Fintype α] {d : ℕ} (a b : α → Fin d) (i : Fin d) :
    ∑j,cellCount a b i j=((univ.filter fun k=>a k=i).card:ℤ) :=by
  classical
  simp only [cellCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm];apply sum_congr rfl;intro x _;by_cases X:a x=i <;>simp [X]

theorem diagram_matrix (μ : YoungDiagram) (self : μ.transpose=μ)
    {α : Type*} [Fintype α] (a b : α → Fin (μ.colLen 0))
    (ha : ∀i,(univ.filter fun x=>a x=i).card=μ.rowLen i.val)
    (hb : ∀j,(univ.filter fun x=>b x=j).card=μ.rowLen j.val)
    (inject : Function.Injective fun k=>(a k,b k)) : cellCount a b=diagramBit μ :=by
  classical
  let u (i : Fin (μ.colLen 0)) : ℤ := 2*(μ.rowLen i.val:ℤ)-1
  let v (j : Fin (μ.colLen 0)) : ℤ := -2*j.val
  have H : thresholdCell u v=diagramBit μ :=by
    funext i j;have M : 0 < u i+v j ↔ j.val < μ.rowLen i.val :=by dsimp [u,v];omega
    simp [thresholdCell,diagramBit,M]
  rw [←H];apply threshold_rigidity u v (by intro i j;dsimp [u,v];omega)
  · intro i j;unfold cellCount;positivity
  · intro i j;unfold cellCount;norm_cast;apply Finset.card_le_one.mpr;intro x hx y hy
    simp only [mem_filter,mem_univ,true_and] at hx hy;exact inject (Prod.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm))
  · intro i;rw [H,diagramBit_row μ self,row_count,ha]
  · intro j;rw [H]
    calc
      ∑i,cellCount a b i j = ∑i,cellCount b a j i := by
        apply sum_congr rfl;intro i _;simp [cellCount,and_comm]
      _ = (μ.rowLen j.val:ℤ) := by rw [row_count,hb]
      _ = ∑i,diagramBit μ j i := (diagramBit_row μ self j).symm
      _ = ∑i,diagramBit μ i j := by apply sum_congr rfl;intro i _;exact diagramBit_symm μ self j i

theorem tableau_transversal_member {n : ℕ} {μ : YoungDiagram} (self : μ.transpose=μ)
    (s t : Tableau n μ) (H : Function.Injective fun x=>((s x).val.1,(t x).val.1))
    (x : Fin n) : ((s x).val.1,(t x).val.1)∈μ := by
  classical
  have inj : Function.Injective fun x=>(rowWord s x,rowWord t x) :=
    fun z w e=>H (congrArg (fun P=>((P.1:Fin _).val,(P.2:Fin _).val)) e)
  have E:=congrFun (congrFun (diagram_matrix μ self (rowWord s) (rowWord t)
    (rowWord_content s) (rowWord_content t) inj) (rowWord s x)) (rowWord t x)
  have pos : 0<cellCount (rowWord s) (rowWord t) (rowWord s x) (rowWord t x) :=by
    unfold cellCount;exact_mod_cast Finset.card_pos.mpr (show (univ.filter fun y=>rowWord s y=rowWord s x ∧ rowWord t y=rowWord t x).Nonempty from ⟨x,by simp⟩)
  rw [E] at pos;unfold diagramBit at pos;split_ifs at pos with h
  · exact YoungDiagram.mem_iff_lt_rowLen.mpr h
  · omega

/-- Literal forced Ferrers incidence of the two column colors under the sign
intertwiner pairing, hence confinement for every short column and every k. -/
theorem short_labels_force_top {n : ℕ} {μ : YoungDiagram} (self : μ.transpose=μ)
    (s t : Tableau n μ) (J : (spechtRep s).Equiv (signTwist (spechtRep t)))
    (nz : dotProduct (J (polytabloidVector s)).val (polytabloid t) ≠ 0)
    (x : Fin n) (k : ℕ) (short : μ.colLen (s x).val.2≤k) : (t x).val.2<k :=by
  have T:=nonzero_pair_transversal s t J nz
  have trans : μ.transpose.transpose=μ.transpose :=congrArg YoungDiagram.transpose self
  have F:=tableau_transversal_member trans (transposeTableau s) (transposeTableau t) T x
  have M : ((s x).val.2,(t x).val.2)∈μ.transpose := F
  have R:=YoungDiagram.mem_iff_lt_rowLen.mp M
  rw [YoungDiagram.rowLen_transpose] at R;omega

#print axioms diagram_matrix
#print axioms short_labels_force_top
end
end KiwiLean.S0047
