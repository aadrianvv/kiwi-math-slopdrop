module

public import KiwiLean.SpeyerP2bcSupport.P2bEulerTropicalFubini

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

inductive CellSign | neg | zero | pos
deriving DecidableEq

instance : Finite CellSign := Finite.of_injective (fun s => (match s with | .neg => 0 | .zero => 1 | .pos => 2 : Fin 3)) (by intro a b; cases a <;> cases b <;> decide)
noncomputable instance : Fintype CellSign := Fintype.ofFinite _

noncomputable def signAt (x : ℝ) : CellSign := if x<0 then .neg else if x=0 then .zero else .pos

theorem signAt_neg (x : ℝ) : signAt x=.neg ↔ x<0 := by
  by_cases h : x<0 <;> by_cases q : x=0 <;> simp [signAt,h,q]

theorem signAt_zero (x : ℝ) : signAt x=.zero ↔ x=0 := by
  by_cases h : x<0 <;> by_cases q : x=0 <;> simp [signAt,h,q]

theorem signAt_pos (x : ℝ) : signAt x=.pos ↔ 0<x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [signAt,h,h.not_gt]
  · simp [signAt]
  · simp [signAt,h.not_gt,h.ne',h]

def arrangementRegion {n : ℕ} {L : Type*} (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ)
    (s : L→CellSign) : Set (XSpace n) :=
  {x | ∀ k, signAt (ℓ k x-b k)=s k}

noncomputable def arrangementDirection {n : ℕ} {L : Type*}
    (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (s : L→CellSign) : Submodule ℝ (XSpace n) :=
  ⨅ k : {k // s k=.zero}, (ℓ k.val).ker

theorem mem_arrangementDirection {n : ℕ} {L : Type*}
    (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (s : L→CellSign) (x : XSpace n) :
    x∈arrangementDirection ℓ s ↔ ∀ k,s k=.zero→ℓ k x=0 := by
  simp [arrangementDirection,Subtype.forall]

set_option maxHeartbeats 850000 in
theorem arrangement_region_chart {n : ℕ} {L : Type*} [Finite L]
    (ℓ : L→XSpace n→ₗ[ℝ]ℝ) (b : L→ℝ) (s : L→CellSign)
    (hN : (arrangementRegion ℓ b s).Nonempty) (hB : eulerBounded (arrangementRegion ℓ b s)) :
    ∃ P : EulerChart n, P.carrier=arrangementRegion ℓ b s := by
  obtain ⟨p,hp⟩ := hN
  let V := arrangementDirection ℓ s
  let W : Set V := {u | ∀ k,s k=.neg→ℓ k (p+u.val)-b k<0} ∩
    {u | ∀ k,s k=.pos→0<ℓ k (p+u.val)-b k}
  have eq : (fun u : V=>p+u.val) '' W=arrangementRegion ℓ b s := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩ k
      cases h : s k with
      | neg => exact (signAt_neg _).mpr (hu.1 k h)
      | pos => exact (signAt_pos _).mpr (hu.2 k h)
      | zero =>
        have H := (mem_arrangementDirection ℓ s u.val).mp u.property k h
        have Hp := (signAt_zero _).mp ((hp k).trans h)
        apply (signAt_zero _).mpr
        rw [map_add,H,add_zero]
        exact Hp
    · intro hx
      have hV : x-p∈V := by
        apply (mem_arrangementDirection ℓ s (x-p)).mpr
        intro k hk
        have h₁ := (signAt_zero _).mp ((hp k).trans hk)
        have h₂ := (signAt_zero _).mp ((hx k).trans hk)
        rw [map_sub]
        linarith
      refine ⟨⟨x-p,hV⟩,?_ ,by simp⟩
      change ((∀ k,s k=.neg→ℓ k (p+(x-p))-b k<0) ∧ (∀ k,s k=.pos→0<ℓ k (p+(x-p))-b k))
      simp only [add_sub_cancel]
      exact ⟨fun k hk=>(signAt_neg _).mp ((hx k).trans hk),fun k hk=>(signAt_pos _).mp ((hx k).trans hk)⟩
  have K : W=(⋂ k : {k // s k=.neg},{u : V | ℓ k.val (p+u.val)-b k.val<0}) ∩
      (⋂ k : {k // s k=.pos},{u : V | 0<ℓ k.val (p+u.val)-b k.val}) := by
    ext u
    simp [W,Subtype.forall]
  have hOp : IsOpen W := by
    rw [K]
    apply IsOpen.inter <;> apply isOpen_iInter_of_finite
    · intro k
      exact isOpen_lt (((ℓ k.val).continuous_of_finiteDimensional.comp
        (continuous_const.add continuous_subtype_val)).sub continuous_const) continuous_const
    · intro k
      exact isOpen_lt continuous_const (((ℓ k.val).continuous_of_finiteDimensional.comp
        (continuous_const.add continuous_subtype_val)).sub continuous_const)
  have hc : Convex ℝ W := by
    intro x hx y hy a c ha hc hh
    refine ⟨?_,?_⟩
    all_goals
      intro k hk
      have hlin : ℓ k (p+(a • x+c • y : V).val)-b k =
          a*(ℓ k (p+x.val)-b k)+c*(ℓ k (p+y.val)-b k) := by
        simp only [Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,smul_eq_mul]
        linear_combination -(ℓ k p-b k)*hh
      rw [hlin]
    · have h₁ := hx.1 k hk
      have h₂ := hy.1 k hk
      by_cases ha' : a=0
      · simp_all
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm ha')) h₁)
          (mul_nonpos_of_nonneg_of_nonpos hc h₂.le)
    · have h₁ := hx.2 k hk
      have h₂ := hy.2 k hk
      by_cases ha' : a=0
      · simp_all
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) h₁) (mul_nonneg hc h₂.le)
  exact ⟨⟨V,p,W,hOp,hc,eq.symm ▸ hB⟩,eq⟩

#print axioms arrangement_region_chart
end KiwiLean.Speyer.Structure.Cells
