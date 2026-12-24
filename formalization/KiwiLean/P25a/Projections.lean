import KiwiLean.P25a.Rectangular

/-! R407. Closure of the uniform cut bounds under quantification.
For a witness in the region record all attainable inside codes.
For a witness in the exterior retain the original inside code. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

universe u
variable {α : Type u} {G : GroupOn α} {k : ℕ} {σ : Type}

def extra {β : Type*} (x : σ → β) (z : β) : σ ⊕ Unit → β :=
  Sum.elim x (fun _ => z)

namespace Rectangular

theorem neg {R : (σ → α) → Prop} (r : Rectangular G k R) :
    Rectangular G k (fun x => ¬R x) := r.bool r (fun p _ => ¬p)

theorem project [Nonempty α] {R : (σ ⊕ Unit → α) → Prop} (r : Rectangular G k R) :
    Rectangular G k (fun x => ∃ z, R (extra x z)) := by
  classical
  intro s
  obtain ⟨A,_,ca⟩ := r (extra s true)
  obtain ⟨B,_,cb⟩ := r (extra s false)
  refine ⟨Set A × B,inferInstance,fun X h => ?_⟩
  obtain ⟨a,ok⟩ := ca X h
  obtain ⟨b,good⟩ := cb X h
  let d := Classical.arbitrary α
  let code (x : σ → α) : Set A × B :=
    ({t | ∃ z ∈ X, a (extra x z) = t},b (extra x d))
  have transfer (x x' y) (u : InPart X s x) (v : InPart X s x') (w : OutPart X s y)
      (e : code x = code x') (hit : ∃ z, R (extra (joinAt s x y) z)) :
      ∃ z, R (extra (joinAt s x' y) z) := by
    obtain ⟨z,hz⟩ := hit
    by_cases m : z ∈ X
    · have h1 : a (extra x z) ∈ (code x').1 := e ▸ (show a (extra x z) ∈ (code x).1
        from ⟨z,m,rfl⟩)
      obtain ⟨z',m',eq⟩ := h1
      have inside (q : σ → α) (uq : InPart X s q) (t) (ht : t ∈ X) :
          InPart X (extra s true) (extra q t) := by
        rintro (i|i) j
        · exact uq i j
        · exact ht
      have out : OutPart X (extra s true) (extra y d) := by
        rintro (i|i) j
        · exact w i j
        · cases j
      have join (q : σ → α) (t) : joinAt (extra s true) (extra q t) (extra y d) =
          extra (joinAt s q y) t := by
        funext i; rcases i with i|i <;> rfl
      have t := ok _ _ _ (inside _ u _ m) (inside _ v _ m') out eq.symm
      rw [join,join] at t
      exact ⟨z',t.mp hz⟩
    · have inside (q : σ → α) (uq : InPart X s q) :
          InPart X (extra s false) (extra q d) := by
        rintro (i|i) j
        · exact uq i j
        · cases j
      have out : OutPart X (extra s false) (extra y z) := by
        rintro (i|i) j
        · exact w i j
        · exact m
      have join (q : σ → α) : joinAt (extra s false) (extra q d) (extra y z) =
          extra (joinAt s q y) z := by
        funext i; rcases i with i|i <;> rfl
      have t := good _ _ _ (inside _ u) (inside _ v) out (congrArg Prod.snd e)
      rw [join,join] at t
      exact ⟨z,t.mp hz⟩
  exact ⟨code,fun x x' y u v w e =>
    ⟨transfer x x' y u v w e,transfer x' x y v u w e.symm⟩⟩

theorem forall_extra [Nonempty α] {R : (σ ⊕ Unit → α) → Prop} (r : Rectangular G k R) :
    Rectangular G k (fun x => ∀ z, R (extra x z)) :=
  r.neg.project.neg.congr (fun _ => by simp)

#print axioms project
end Rectangular
end KiwiLean.P25a
