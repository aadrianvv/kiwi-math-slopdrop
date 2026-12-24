import KiwiLean.R398.DiameterEvents

/-!
# Graph distance in the unit triangular lattice

Three integer linear coordinates change by at most one per step.
One can decrease their maximum absolute value at each step toward
zero. This gives the actual shortest-path metric, not the auxiliary
two-coordinate box norm.
-/

namespace KiwiLean.R398

open Filter MeasureTheory Real Set
open KiwiLean.R404.Triangular
open scoped ENNReal Topology
noncomputable section

def graphRange (x : Site) : ℕ := max (max x.1.natAbs x.2.natAbs) (x.1+x.2).natAbs

theorem graphRange_step {x y : Site} (e : adjacent x y) :
    graphRange y ≤ graphRange x + 1 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [adjacent,graphRange] at e ⊢
  rcases e with ⟨h,k⟩|⟨k,h⟩|⟨k,h⟩ <;> obtain ⟨_,_⟩ := abs_le.mp h.le <;> omega

theorem graphRange_lower {x : Site} {n : ℕ} (p : PathTo n x) : graphRange x ≤ n := by
  obtain ⟨u,h₀,h₁,h⟩ := p
  have cmp (i : Fin (n+1)) : graphRange (u i) ≤ i.val := by
    induction i using Fin.induction with
    | zero => rw [h₀];exact le_rfl
    | succ i ih => exact (graphRange_step (h i)).trans (Nat.succ_le_succ ih)
  simpa only [h₁,Fin.val_last] using cmp (Fin.last n)

theorem graphRange_pred (x : Site) (hx : graphRange x ≠ 0) :
    ∃ y, adjacent y x ∧ graphRange x = graphRange y+1 := by
  obtain ⟨a,b⟩ := x
  change max (max a.natAbs b.natAbs) (a+b).natAbs ≠ 0 at hx
  rcases lt_trichotomy a 0 with l|m|r
  · rcases le_or_gt b 0 with b'|b'
    · exact ⟨(a+1,b),by simp [adjacent],by simp only [graphRange];omega⟩
    exact ⟨(a+1,b-1),by simp [adjacent],by simp only [graphRange];omega⟩
  · subst a
    rcases le_or_gt b 0 with b'|b'
    · exact ⟨(0,b+1),by simp [adjacent],by simp only [graphRange];omega⟩
    exact ⟨(0,b-1),by simp [adjacent],by simp only [graphRange];omega⟩
  rcases le_or_gt 0 b with b'|b'
  · exact ⟨(a-1,b),by simp [adjacent],by simp only [graphRange];omega⟩
  exact ⟨(a-1,b+1),by simp [adjacent],by simp only [graphRange];omega⟩

theorem graphRange_path (x : Site) : Nonempty (PathTo (graphRange x) x) := by
  generalize eq : graphRange x = n
  induction n generalizing x with
  | zero =>
    have same : x = 0 := by
      obtain ⟨a,b⟩ := x
      simp only [graphRange] at eq
      exact Prod.ext (show a = 0 by omega) (show b = 0 by omega)
    subst x
    exact ⟨fun _ => 0,rfl,rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y,e,hy⟩ := graphRange_pred x (by omega)
    obtain ⟨u,hu,hv,step⟩ := ih y (by omega)
    refine ⟨Fin.snoc u x,?_,Fin.snoc_last _ _,?_⟩
    · simpa only [Fin.snoc_apply_zero] using hu
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.succ_last,hv] using e
    simpa [← Fin.castSucc_succ] using step j

theorem graphRange_shortest (x : Site) :
    IsLeast {n : ℕ | Nonempty (PathTo n x)} (graphRange x) :=
  ⟨graphRange_path x,fun _ p => p.elim graphRange_lower⟩

def graphArmEvent (r : ℝ) : Set Config :=
  {ω | ∃ x ∈ originCluster ω, r < (graphRange x:ℝ)}

end
end KiwiLean.R398
