import KiwiLean.P6b.TwoPartWindow
import KiwiLean.P6b.BranchStability

/-! In two colors a returned vertex either belongs to an ordinary
class, or misses both. The latter case has exactly one factor 1/a
and one collision surcharge b, regardless of the initial assignment. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6b.Deletion Finset
noncomputable section

variable {p : ℝ} {U : Type}

def missed (p : ℝ) (J : U → Finset Bool) (u : U) :=
  ∑ i ∈ J u, branchMass 1 p true i

theorem missed_split (hl : 1/2 < p) (hu : p < 1)
    {J : U → Finset Bool} {g : U → Bool} (hg : ∀ u, g u ∈ J u)
    (ht : ∀ u, missed p J u = branchMass 1 p true (g u) ∨
      branchMass 1 p true (g u) = largeMass 1 p) (u : U) :
    (J u = {g u} ∧ missed p J u = branchMass 1 p true (g u)) ∨
    (J u = univ ∧ g u = false ∧ missed p J u = 1) := by
  obtain ⟨hb,hba,hs,_⟩ := pair_profile hl hu
  by_cases hh : J u = univ
  · have hm : missed p J u = 1 := by
      rw [missed,hh,Fintype.sum_bool,add_comm]
      exact hs
    refine .inr ⟨hh,?_,hm⟩
    cases he : g u with
    | false => rfl
    | true =>
      have ht' := ht u
      rw [he,hm] at ht'
      change 1 = smallMass 1 p ∨ smallMass 1 p = largeMass 1 p at ht'
      rcases ht' with h|h <;> linarith
  · have he : J u = {g u} := by
      ext i
      rw [mem_singleton]
      refine ⟨fun hi ↦ ?_,fun hi ↦ hi.symm ▸ hg u⟩
      by_contra hne
      apply hh
      ext j
      have hj : j = i ∨ j = g u := by
        generalize g u = k at hne ⊢
        cases i <;> cases j <;> cases k <;>
          first | exact .inl rfl | exact .inr rfl | exact (hne rfl).elim
      refine ⟨fun _ ↦ mem_univ j, fun _ ↦ ?_⟩
      exact hj.elim (fun h ↦ h.symm ▸ hi) (fun h ↦ h.symm ▸ hg u)
    exact .inl ⟨he,by simp [missed,he]⟩

variable [Fintype U]

def holes (J : U → Finset Bool) := univ.filter (fun u ↦ J u = univ)

theorem hole_account (hl : 1/2 < p) (hu : p < 1)
    {J : U → Finset Bool} {g : U → Bool} (hg : ∀ u, g u ∈ J u)
    (ht : ∀ u, missed p J u = branchMass 1 p true (g u) ∨
      branchMass 1 p true (g u) = largeMass 1 p) :
    (∑ u, (missed p J u - branchMass 1 p true (g u))) = (holes J).card*smallMass 1 p ∧
    (∏ u, missed p J u) / (∏ u, branchMass 1 p true (g u)) =
      Real.exp (credit p * (holes J).card) := by
  obtain ⟨hb,hba,hs,_⟩ := pair_profile hl hu
  have ha := hb.trans hba
  have hcase (u : U) :
      missed p J u - branchMass 1 p true (g u) = (if J u = univ then smallMass 1 p else 0) ∧
      missed p J u / branchMass 1 p true (g u) =
        (if J u = univ then Real.exp (credit p) else 1) := by
    rcases missed_split hl hu hg ht u with ⟨h,h'⟩|⟨h,hg',h'⟩
    · have hne : J u ≠ univ := by
        intro he
        have hc := congrArg Finset.card (h.symm.trans he)
        simp at hc
      have hp : 0 < branchMass 1 p true (g u) := by
        cases g u
        · exact ha
        · exact hb
      rw [ite_eq_right hne,ite_eq_right hne,h',sub_self,div_self hp.ne']
      exact ⟨rfl,rfl⟩
    · rw [ite_eq_left h,ite_eq_left h,h',hg']
      change 1-largeMass 1 p = smallMass 1 p ∧ 1/largeMass 1 p = Real.exp (credit p)
      exact ⟨by linarith, by rw [credit,Real.exp_neg,Real.exp_log ha,one_div]⟩
  constructor
  · rw [sum_congr rfl (fun u _ ↦ (hcase u).1),← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  · rw [← prod_div_distrib,prod_congr rfl (fun u _ ↦ (hcase u).2),← prod_filter,
      prod_const,mul_comm (credit p),Real.exp_nat_mul]
    rfl

theorem hole_pressure (hl : 1/2 < p) (hu : p < 1)
    {J : U → Finset Bool} {g : U → Bool} (hg : ∀ u, g u ∈ J u)
    (ht : ∀ u, missed p J u = branchMass 1 p true (g u) ∨
      branchMass 1 p true (g u) = largeMass 1 p)
    {z : U → ℝ} (hz : ∀ u, missed p J u ≤ z u) {D : ℝ}
    (hD : (∑ u, (z u - branchMass 1 p true (g u))) ≤ D) :
    (holes J).card * smallMass 1 p ≤ D ∧
    ((holes J).card * smallMass 1 p = D → ∀ u, z u = missed p J u) := by
  have hh := (hole_account hl hu hg ht).1
  constructor
  · rw [← hh]
    exact (sum_le_sum (fun u _ ↦ sub_le_sub (hz u) le_rfl)).trans hD
  · intro he u
    have H := single_le_sum (s := univ) (f := fun v ↦ z v - missed p J v)
      (fun v _ ↦ sub_nonneg.mpr (hz v)) (mem_univ u)
    rw [sum_sub_distrib] at H hh hD
    exact le_antisymm (by linarith only [H,hh,hD,he]) (hz u)

#print axioms missed_split
#print axioms hole_account
#print axioms hole_pressure
end
end KiwiLean.P6b.TwoPart
