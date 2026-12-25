module

public import KiwiLean.R420.CircuitChamberSwitch

/-! # The finite arrangement of actual circuit walls

The linear forms defining the hyperplanes are produced from the common
row frame. Different (d+1)-subsets have different hyperplanes. At a
parameter where just one of these forms vanishes, every actual dual
vertex is simple or has that exact (d+1)-set of tight inequalities.
At most one vertex of the latter type exists. -/
public section
noncomputable section
namespace KiwiLean.R420.Wall
open Module
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {θ : Fin d → V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))
abbrev FullCircuits (V : Type*) (d : ℕ) := {C : Finset V // C.card=d+1}

def equation (c : V→ℝ) : Dual ℝ (V→ℝ) :=
  ∑ j, c j • (LinearMap.proj j : (V→ℝ) →ₗ[ℝ] ℝ)

omit [DecidableEq V] in
theorem equation_val (c t : V→ℝ) : equation c t=value c t := by
  simp only [equation,value,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq V] in
theorem equation_zero_iff {C : Finset V} {w : V} {c : V→ℝ}
    (cut : NormalizedRelation θ C w c) (fit : DeleteFit θ C) (t : V→ℝ) :
    equation c t=0 ↔ ∃ x : H, ∀ j∈C,x.val j=t j := by
  rw [equation_val]
  obtain ⟨h,hm,co⟩ := fit w cut.center t
  have res := residue_at cut t w hm co
  rw [cut.one,mul_one] at res
  constructor
  · intro z
    have same := sub_eq_zero.mp (res.symm.trans z)
    refine ⟨⟨h,hm⟩,fun j jC => ?_⟩
    by_cases e : j=w
    · exact e ▸ same.symm
    exact co _ jC e
  rintro ⟨x,xt⟩
  rw [residue_at cut t w x.property (fun j jC _ => xt _ jC),xt _ cut.center,sub_self,zero_mul]

theorem realized_equations (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d) :
    ∃ c : FullCircuits V d → V → ℝ,
      (∀ Q, ∃ w, NormalizedRelation θ Q.val w (c Q)) ∧
      (∀ Q P : FullCircuits V d, Q≠P → ∃ z, equation (c Q) z=0 ∧ equation (c P) z≠0) ∧
      ∀ Q t, equation (c Q) t=0 ↔ ∃ x : H, ∀ j∈Q.val,x.val j=t j := by
  classical
  have one (Q : FullCircuits V d) : ∃ c : V→ℝ, ∃ w, NormalizedRelation θ Q.val w c := by
    obtain ⟨w,wQ⟩ := Finset.card_pos.mp (by rw [Q.property]; omega : 0 < Q.val.card)
    obtain ⟨c,ok⟩ := normalized_exists (R.circuit_delete Q.property) Q.property dim wQ
    exact ⟨c,w,ok⟩
  choose c w norm using one
  refine ⟨c,fun Q => ⟨_,norm Q⟩,?_,fun Q => equation_zero_iff (norm Q) (R.circuit_delete Q.property)⟩
  intro Q P ne
  have ns : ¬P.val⊆Q.val := fun sub => ne (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [P.property,Q.property])).symm)
  obtain ⟨j,jP,jQ⟩ := Finset.not_subset.mp ns
  have ev (a : V→ℝ) : equation a (Pi.single j (1:ℝ))=a j := by
    simp [equation_val,value,Pi.single_apply,ite_mul]
  exact ⟨Pi.single j 1,(ev _).trans ((norm Q).offC _ jQ),
    ev _ ▸ (support_exact (norm P) (R.circuit_delete P.property) j).mpr jP⟩

end KiwiLean.R420.Wall
namespace KiwiLean.R420.DualPivot
open Module
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {H : Submodule ℝ (V→ℝ)} {t : V→ℝ}
local notation "N" => Nodes H t

omit [DecidableEq V] in
theorem enough_tight (x : N) (dim : finrank ℝ H=d) : d ≤ (active t x.val).card := by
  let F:=active t x.val
  let read : H →ₗ[ℝ] (F→ℝ) := (LinearMap.funLeft ℝ ℝ Subtype.val).comp H.subtype
  have inj : Function.Injective read := by
    intro a b eq
    exact x.property.2 a b fun j hj => congrFun eq (⟨j,hj⟩ : F)
  have size := LinearMap.finrank_le_finrank_of_injective (f:=read) inj
  rwa [dim,finrank_pi,Fintype.card_coe] at size

theorem regular_or_circuit (x : N) (dim : finrank ℝ H=d) (C : Finset V)
    (unique : ∀ Q : Wall.FullCircuits V d,
      (∃ h : H, ∀ j∈Q.val,h.val j=t j) → Q.val=C) :
    (active t x.val).card=d ∨ active t x.val=C := by
  classical
  obtain ⟨F,sub,fs⟩ := Finset.exists_subset_card_eq (enough_tight x dim)
  by_cases small : active t x.val⊆F
  · exact .inl ((congrArg Finset.card (Finset.Subset.antisymm small sub)).trans fs)
  right
  obtain ⟨j,jx,jF⟩ := Finset.not_subset.mp small
  have cut (k : V) (kx : k∈active t x.val) (kF : k∉F) : insert k F=C := by
    let Q : Wall.FullCircuits V d := ⟨insert k F,by rw [Finset.card_insert_of_notMem kF,fs]⟩
    exact unique Q ⟨x.val,fun l hl => mem_active.mp ((Finset.insert_subset_iff.mpr ⟨kx,sub⟩) hl)⟩
  have eq := cut j jx jF
  refine Finset.Subset.antisymm (fun k kx => ?_) (eq ▸ Finset.insert_subset_iff.mpr ⟨jx,sub⟩)
  by_cases kF : k∈F
  · exact eq ▸ Finset.mem_insert_of_mem kF
  exact cut k kx kF ▸ Finset.mem_insert_self _ _

theorem only_one_singular (s : N) (C : Finset V) (cs : active t s.val=C)
    (dim : finrank ℝ H=d) (unique : ∀ Q : Wall.FullCircuits V d,
       (∃ h : H, ∀ j∈Q.val,h.val j=t j) → Q.val=C) :
    ∀ x : N, x≠s → (active t x.val).card=d := by
  intro x ne
  exact (regular_or_circuit x dim C unique).resolve_right (fun eq =>
    ne (active_inj t (eq.trans cs.symm)))

#print axioms only_one_singular
#print axioms KiwiLean.R420.Wall.realized_equations
end KiwiLean.R420.DualPivot
