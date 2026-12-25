module

public import KiwiLean.R420.CircuitExposedFaces

/-! # The exposed-face definition agrees with the actual feasible-row catalogue

For positive support t, a nonnegative affine support row with some positive
entry has a strictly positive constant coefficient relative to t. Its zero
set is therefore exactly the tight set of a feasible row. Together with
the actual pivot and exposure lemmas, this gives the entire boundary
complex in ordinary simple chambers; it does not posit a face list.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    {H : Submodule ℝ (V→ℝ)} {t : V→ℝ} {d : ℕ}

def PresentedFace (U : Submodule ℝ (V→ℝ)) (S : Finset V) : Prop :=
  ∃ b∈U, (∀ j,0≤b j) ∧ (∃ j,0<b j) ∧ ∀ j,j∈S ↔ b j=0

omit [DecidableEq V] in
theorem affine_tight_iff (positive : ∀ j,0<t j)
    (center : ∀ u : H, (∀ j, u.val j ≤ 0) → u=0) (S : Finset V) :
    PresentedFace ((ℝ ∙ t)⊔H) S ↔ ∃ x : H, Feasible t x ∧ active t x=S := by
  classical
  constructor
  · rintro ⟨b,hb,nn,⟨k,pk⟩,zeros⟩
    obtain ⟨a,ma,v,hv,eq⟩ := Submodule.mem_sup.mp hb
    obtain ⟨α,rfl⟩ := Submodule.mem_span_singleton.mp ma
    have read (j : V) : α*t j+v j=b j := congrFun eq j
    have pos : 0<α := by
      by_contra! h
      let x : H := ⟨-v,H.neg_mem hv⟩
      have zero : x=0 := center x (fun j => by
        change -v j≤0
        linarith [read j,nn j,mul_nonpos_of_nonpos_of_nonneg h (positive j).le])
      have vk : v k=0 := neg_eq_zero.mp (congrArg (fun u : H => u.val k) zero)
      linarith [read k,mul_nonpos_of_nonpos_of_nonneg h (positive k).le]
    let x : H := ⟨-(α⁻¹ • v),H.neg_mem (H.smul_mem _ hv)⟩
    have calcj (j : V) : α*(t j-x.val j)=b j := by
      change α*(t j- -(α⁻¹*v j))=b j
      rw [sub_neg_eq_add,mul_add,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul,read]
    refine ⟨x,fun j => sub_nonneg.mp ((mul_nonneg_iff_of_pos_left pos).mp ((calcj _).symm ▸ nn j)),?_⟩
    ext j
    rw [mem_active,zeros,← calcj, mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,eq_comm]
  rintro ⟨x,hx,rfl⟩
  let b : V→ℝ := t-x.val
  have some : ∃ j,0<b j := by
    by_contra! h
    have val : x.val=t := funext fun j => le_antisymm (hx j) (sub_nonpos.mp (h j))
    have no := center (-x) (fun j => by change -x.val j≤0; rw [val]; exact neg_nonpos.mpr (positive j).le)
    let k : V := Classical.arbitrary V
    have z := congrArg (fun u : H => u.val k) (neg_eq_zero.mp no)
    exact (positive k).ne' ((congrFun val k).symm.trans z)
  refine ⟨b,Submodule.mem_sup.mpr ⟨t,Submodule.mem_span_singleton_self _, -x.val,
     H.neg_mem x.property,(sub_eq_add_neg _ _).symm⟩,
     fun j => sub_nonneg.mpr (hx j),some,?_⟩
  intro j
  rw [mem_active]
  change x.val j=t j ↔ t j-x.val j=0
  rw [sub_eq_zero,eq_comm]

theorem affine_faces_by_nodes (R : RowFrame H d) (positive : ∀ j,0<t j)
    (center : ∀ u : H, (∀ v, u.val v ≤ 0) → u=0)
    (simple : ∀ z : Nodes H t,(active t z.val).card=d) (S : Finset V) :
    PresentedFace ((ℝ ∙ t)⊔H) S ↔ ∃ z : Nodes H t,S⊆active t z.val :=
  (affine_tight_iff positive center S).trans (face_rows_iff R center simple S)

#print axioms affine_faces_by_nodes
end KiwiLean.R420.DualPivot
