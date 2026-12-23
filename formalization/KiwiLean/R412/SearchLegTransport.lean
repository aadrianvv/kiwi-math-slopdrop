import KiwiLean.R412.SearchChartWords
import KiwiLean.R412.Potential
import KiwiLean.R412.SheetTable

/-! A chart-word permutation matches **positions bijectively**, including
when two projected triples coincide. This matters for the distinct-slot
side discipline, not merely for total cost. Potential-carrying inequalities
are also invariant for all potentials; no physical trail order is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.ChartWord
variable {X E Y I B L α : Type*} {N : ℕ}

private def extend {m n : ℕ} (a : Fin m ≃ Fin n) : Fin (m+1) ≃ Fin (n+1) where
  toFun := Fin.cases 0 (fun i => (a i).succ)
  invFun := Fin.cases 0 (fun i => (a.symm i).succ)
  left_inv := by intro i; refine Fin.cases ?_ (fun u => ?_) i <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun u => ?_) i <;> simp

private def sw (n : ℕ) : Fin (n+1+1) → Fin (n+1+1) :=
  Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ)

private theorem sw_invol (n : ℕ) : Function.Involutive (sw n) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  exact Fin.cases rfl (fun k => rfl) j

/-- The bijection matches triples, not just distinct values in the list. -/
theorem perm_positions {s t : List α} (h : s.Perm t) :
    ∃ a : Fin s.length ≃ Fin t.length, ∀ i, s.get i=t.get (a i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons x h ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨extend a,fun i => Fin.cases rfl (fun j => ?_) i⟩
    exact ha j
  | swap x y v =>
    refine ⟨⟨sw v.length,sw v.length,sw_invol _,sw_invol _⟩,fun i => ?_⟩
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => rfl) j
  | trans _ _ ih ih' =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ih'
    exact ⟨a.trans b,fun i => (ha i).trans (hb _)⟩

variable {s t : ChartWord X E} (h : s.Perm t)

def Matches (s t : ChartWord X E) (i : Fin s.length ≃ Fin t.length) : Prop := ∀ j,s.get j=t.get (i j)

include h in
theorem sides_of_perm (S : Adaptive.Sheet X I B L E N) : S.Sides s.parts ↔ S.Sides t.parts := by
  suffices one : ∀ {v w : ChartWord X E}, v.Perm w → S.Sides w.parts → S.Sides v.parts from ⟨one h.symm,one h⟩
  intro v w hw hs i j hij
  obtain ⟨a,ha⟩ := perm_positions hw
  obtain ⟨b,hb⟩ := hs (a i) (a j) (fun he => hij (a.injective he))
  refine ⟨b,?_⟩
  dsimp only [ChartWord.parts] at hb ⊢
  rw [ha i,ha j]; exact hb

include h in
theorem potential_of_perm [MetricSpace Y] {D : ℝ} (T : Adaptive.Host Y E)
    (A : E → Adaptive.ProjectionAxis X D) (u v : Y) :
    s.parts.Carries T A u v ↔ t.parts.Carries T A u v := by
  have same (φ : Y → ℝ) : s.parts.Contributions T A φ=t.parts.Contributions T A φ := by
    obtain ⟨a,ha⟩ := perm_positions h
    let f := fun (q : E × X × X) => |φ (Parts.position T A q.1 q.2.2)-φ (Parts.position T A q.1 q.2.1)|
    change (∑ i, f (s.get i)) = ∑ i, f (t.get i)
    simp_rw [ha]
    exact a.sum_comp (fun j : Fin t.length => f (t.get j))
  unfold Parts.Carries
  simp only [same]

#print axioms sides_of_perm
#print axioms potential_of_perm
end KiwiLean.R412.ChartWord
