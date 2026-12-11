import KiwiLean.ClumsyPacking.AuditA4Oriented

namespace KiwiLean.AuditA4
open SimpleGraph

variable {V W X : Type*} [AddCommGroup X]

def edgeStep {A : SimpleGraph V} {r : V → ℤ} (f : V → X) (e : OrientedEdge A r) : X :=
  f e.val.2 - f e.val.1

theorem equal_steps {a b c d z : X} (h₁ : a-c=z) (h₂ : b-d=z) : b-a=d-c := by
  calc b-a = ((b-d)-(a-c))+(d-c) := by abel
       _ = _ := by simp [h₁,h₂]

theorem equal_differences {a b c d : X} (h : b-a=d-c) : b-d=a-c := by
  calc b-d = ((b-a)-(d-c))+(a-c) := by abel
       _ = _ := by simp [h]

def syncOrientedEquiv (A : SimpleGraph V) (B : SimpleGraph W)
    (f : V → X) (g : W → X) (rA : V → ℤ) (rB : W → ℤ)
    (hSync : ∀ ⦃a a' : V⦄ ⦃b b' : W⦄, A.Adj a a' → B.Adj b b' →
      f a'-f a=g b'-g b → rA a<rA a' → rB b<rB b') :
    (Σ z : X, OrientedEdge (syncGraph A B f g z) (fun u => rA u.val.1)) ≃
      {ab : OrientedEdge A rA × OrientedEdge B rB //
        edgeStep f ab.1=edgeStep g ab.2} where
  toFun := by
    rintro ⟨z,⟨⟨u,v⟩,hAdj,hr⟩⟩
    have H := equal_steps u.prop v.prop
    exact ⟨(⟨(u.val.1,v.val.1),hAdj.1,hr⟩,
      ⟨(u.val.2,v.val.2),hAdj.2,hSync hAdj.1 hAdj.2 H hr⟩),H⟩
  invFun := by
    rintro ⟨⟨a,b⟩,h⟩
    let z := f a.val.1-g b.val.1
    have H : f a.val.2-g b.val.2=z := equal_differences h
    let u : FiberPair f g z := ⟨(a.val.1,b.val.1),rfl⟩
    let v : FiberPair f g z := ⟨(a.val.2,b.val.2),H⟩
    exact ⟨z,⟨(u,v),⟨a.prop.1,b.prop.1⟩,a.prop.2⟩⟩
  left_inv := by
    rintro ⟨z,⟨⟨⟨u,hz⟩,v⟩,h⟩⟩
    subst z
    rfl
  right_inv := by
    rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,h⟩
    rfl

#print axioms syncOrientedEquiv
end KiwiLean.AuditA4
