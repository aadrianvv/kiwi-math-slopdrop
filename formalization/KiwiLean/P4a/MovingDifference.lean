import KiwiLean.P4a.MovingMesh
import KiwiLean.P4a.MovingHolder

/-! Compare the actual tests on [m,m+s] to continuous killing at zero.
For an empty last mesh, comparison is restricted to negative starts;
no endpoint is artificially added to an observed event. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped symmDiff
noncomputable section

variable {Ω : Type*} {X : ℝ → Ω → ℝ} {H m s B : ℝ}
    {A : Set Ω} {S : Set ℝ} {b : ℝ → ℝ}

def actual (X : ℝ → Ω → ℝ) (S : Set ℝ) (b : ℝ → ℝ) : Set Ω :=
  {ω | ∀ t ∈ S, X t ω ≤ b t}

def level (X : ℝ → Ω → ℝ) (m s u : ℝ) : Set Ω :=
  {ω | ∀ t ∈ Icc m (m+s), X t ω ≤ u}

def observed (m s : ℝ) (S : Set ℝ) : Prop :=
  S = Icc m (m+s) ∨ S = logGrid m s

lemma observed.subset (ho : observed m s S) : S ⊆ Icc m (m+s) := by
  rcases ho with rfl | rfl
  · exact Subset.rfl
  exact fun _ ht ↦ ht.1

private lemma observed.near (ho : observed m s S) {x : ℝ} (hx : x ∈ Icc m (m+s)) :
    (∃ t ∈ S, |x-t| ≤ exp (-m)) ∨ s < exp (-m) := by
  rcases ho with rfl | rfl
  · exact .inl ⟨x,hx,by rw [sub_self,abs_zero]; positivity⟩
  exact (log_mesh hx).imp_right And.right

theorem discrepancy_subset (hm : 0 ≤ m) (hs : 0 ≤ s) (hs' : s ≤ 1) (ho : observed m s S)
    (hA : s = 1 ∨ ∀ ω ∈ A, X m ω < 0) (hB : 0 ≤ B)
    (hb : ∀ t ∈ S, |b t| ≤ B) :
    A ∩ (actual X S b ∆ level X m s 0) ⊆
      meshFailure X H m (exp (-m)) ∪
        (level X m s (B + exp (-m)^(H/4)) \ level X m s (-(B + exp (-m)^(H/4)))) := by
  let d := exp (-m)^(H/4)
  have hd : 0 < d := by unfold d; positivity
  have hi : Icc m (m+s) ⊆ Icc m (m+1) :=
    Icc_subset_Icc le_rfl (add_le_add_right hs' _)
  have hb₀ : level X m s (-(B+d)) ⊆ level X m s 0 := by
    intro ω hω t ht
    exact (hω t ht).trans (by linarith)
  have hb₁ : level X m s (-(B+d)) ⊆ actual X S b := by
    intro ω hω t ht
    exact (hω t (ho.subset ht)).trans (by linarith [(abs_le.mp (hb t ht)).1])
  rintro ω ⟨hω,hdiff⟩
  by_cases hg : ω ∈ meshFailure X H m (exp (-m))
  · exact Or.inl hg
  right
  rcases Set.mem_symmDiff.mp hdiff with ⟨ha,hk⟩ | ⟨hk,ha⟩
  · refine ⟨?_,fun h ↦ hk (hb₀ h)⟩
    intro x hx
    have hc (t : ℝ) (ht : t ∈ Icc m (m+s)) (ht' : |x-t| ≤ exp (-m)) :
        |X x ω-X t ω| ≤ d :=
      le_of_not_gt (fun h ↦ hg ⟨x,hi hx,t,hi ht,ht',h⟩)
    rcases ho.near hx with ⟨t,ht,ht'⟩ | he
    · have h₁ := (ha t ht).trans ((le_abs_self _).trans (hb t ht))
      change X x ω ≤ B+d
      linarith [(abs_le.mp (hc t (ho.subset ht) ht')).2]
    have hs₁ := he.trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr hm))
    have h₀ := hA.resolve_left hs₁.ne
    have hx' : |x-m| ≤ exp (-m) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    change X x ω ≤ B+d
    linarith [h₀ ω hω,(abs_le.mp (hc m ⟨le_rfl,by linarith⟩ hx')).2]
  exact ⟨fun x hx ↦ (hk x hx).trans (by positivity),fun h ↦ ha (hb₁ h)⟩

#print axioms discrepancy_subset
end
end KiwiLean.P4a.Moving
