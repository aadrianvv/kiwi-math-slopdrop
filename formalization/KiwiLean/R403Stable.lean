import KiwiLean.R403Cotlar

/-!
# R403 Part II §3: the subring of finite Gram-cost propagators
-/
open TopologicalSpace Set
noncomputable section
namespace KiwiLean.R403.ColumnSystem
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H}

def stable (C : ColumnSystem F H) (s : C.Seeds) (add : C.Additive) : Subring (H →L[ℂ] H) where
  carrier := {U | ∃ d : ℝ, C.Propagates U d}
  mul_mem' := by
    rintro U V ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.mul k⟩
  add_mem' := by
    rintro U V ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.add k s add⟩
  neg_mem' := by
    rintro U ⟨_,h⟩
    have hh := (Propagates.of_mem s (C.alg.neg_mem C.alg.one_mem)).mul h
    rw [neg_one_mul] at hh
    exact ⟨_,hh⟩
  one_mem' := ⟨_,Propagates.of_mem s C.alg.one_mem⟩
  zero_mem' := ⟨_,Propagates.of_mem s C.alg.zero_mem⟩

lemma mem_stable (s : C.Seeds) (add : C.Additive) {U : H →L[ℂ] H} :
    U ∈ C.stable s add ↔ ∃ d : ℝ, C.Propagates U d := Iff.rfl

lemma alg_le_stable (s : C.Seeds) (add : C.Additive) : C.alg ≤ C.stable s add :=
  fun _ hu ↦ ⟨_,Propagates.of_mem s hu⟩

theorem halfline_stable [SeparableSpace H] (s : C.Seeds) (add : C.Additive)
    (av : C.Integrates) (sep : C.Separates)
    {U : ℝ → H →L[ℂ] H} {V : ℝ → F →L[ℂ] F} {Q : H →L[ℂ] H}
    (h : Cotlar.Coaction C U V) (hm : Cotlar.Cut U Q (Ioi 0)) (hq : IsIdempotentElem Q) :
    Q ∈ C.stable s add := by
  obtain ⟨d,_,hd⟩ := Cotlar.uniform_halfline (F := F) (H := H)
  exact ⟨d,hd h s add av sep hm hq⟩

#print axioms halfline_stable
end KiwiLean.R403.ColumnSystem
