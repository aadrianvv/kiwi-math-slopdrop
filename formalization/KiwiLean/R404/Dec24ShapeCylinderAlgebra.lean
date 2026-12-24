import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! K1613, §3. Every element of the cylinder algebra is a continuous
function of a finite tuple of test evaluations. If the evaluations
separate points, Stone–Weierstrass approximates arbitrary continuous
tests uniformly on each compact subset. No countability is needed. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter
open scoped Topology

variable {X I : Type*} [TopologicalSpace X]

def finiteRead (e : I→C(X,ℝ)) {n : ℕ} (a : Fin n→I) : C(X,Fin n→ℝ) :=
  ⟨fun x i => e (a i) x,continuous_pi fun i => (e (a i)).continuous⟩

private def leftRead (n m : ℕ) : C((Fin (n+m)→ℝ), (Fin n→ℝ)) :=
  ⟨fun v i => v (Fin.castAdd m i),continuous_pi fun _i => continuous_apply _⟩

private def rightRead (n m : ℕ) : C((Fin (n+m)→ℝ), (Fin m→ℝ)) :=
  ⟨fun v i => v (Fin.natAdd n i),continuous_pi fun _i => continuous_apply _⟩

def cylinderAlgebra (e : I→C(X,ℝ)) : Subalgebra ℝ C(X,ℝ) where
  carrier := {f | ∃ (n : ℕ) (a : Fin n→I) (ψ : C((Fin n→ℝ),ℝ)), ∀ x, f x=ψ (finiteRead e a x)}
  zero_mem' := ⟨0,Fin.elim0,ContinuousMap.const _ 0,fun _ => rfl⟩
  one_mem' := ⟨0,Fin.elim0,ContinuousMap.const _ 1,fun _ => rfl⟩
  algebraMap_mem' r := ⟨0,Fin.elim0,ContinuousMap.const _ r,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨n,a,φ,hφ⟩ ⟨m,b,ψ,hψ⟩
    refine ⟨n+m,Fin.append a b,φ.comp (leftRead n m)+ψ.comp (rightRead n m),?_⟩
    intro x
    change f x+g x=φ (fun i => e ((Fin.append a b) (Fin.castAdd m i)) x)+
      ψ (fun i => e ((Fin.append a b) (Fin.natAdd n i)) x)
    simp only [Fin.append_left,Fin.append_right,hφ,hψ,finiteRead,ContinuousMap.coe_mk]
  mul_mem' := by
    rintro f g ⟨n,a,φ,hφ⟩ ⟨m,b,ψ,hψ⟩
    refine ⟨n+m,Fin.append a b,φ.comp (leftRead n m)*ψ.comp (rightRead n m),?_⟩
    intro x
    change f x*g x=φ (fun i => e ((Fin.append a b) (Fin.castAdd m i)) x)*
      ψ (fun i => e ((Fin.append a b) (Fin.natAdd n i)) x)
    simp only [Fin.append_left,Fin.append_right,hφ,hψ,finiteRead,ContinuousMap.coe_mk]

theorem eval_mem_cylinderAlgebra (e : I→C(X,ℝ)) (i : I) : e i ∈ cylinderAlgebra e :=
  ⟨1,fun _ => i,⟨fun v => v 0,continuous_apply 0⟩,fun _ => rfl⟩

theorem cylinderAlgebra_separates (e : I→C(X,ℝ))
    (sep : ∀ x y : X, x≠y → ∃ i, e i x≠e i y) : (cylinderAlgebra e).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ := sep x y hxy
  exact ⟨(e i : X→ℝ),⟨e i,eval_mem_cylinderAlgebra e i,rfl⟩,hi⟩

theorem finite_cylinder_approximation (e : I→C(X,ℝ))
    (sep : ∀ x y : X, x≠y → ∃ i, e i x≠e i y)
    (f : C(X,ℝ)) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0<ε) :
    ∃ (n : ℕ) (a : Fin n→I) (ψ : C((Fin n→ℝ),ℝ)), ∀ x∈K,
      ‖ψ (finiteRead e a x)-f x‖<ε := by
  obtain ⟨g,hg,hnear⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (cylinderAlgebra_separates e sep) f hK hε
  obtain ⟨n,a,ψ,hψ⟩ := hg
  exact ⟨n,a,ψ,fun x hx => by rw [←hψ x]; exact hnear x hx⟩

#print axioms finite_cylinder_approximation
end KiwiLean.R404.Shape
end
