module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignRecurrence

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators
open scoped Classical
variable {E : Type*} [DecidableEq E]

/-- Every completion of a partial coloring survives. F S T means that T
gives the true coordinates of an allowed coloring of S. -/
def liveFiber (F : Finset E → Finset E → Prop) (J S T : Finset E) : Prop :=
  ∀ C ∈ (S ∩ J).powerset, F S (T ∪ C)

noncomputable def fiberCount (F : Finset E → Finset E → Prop) (J S : Finset E) : ℤ :=
  ∑ T ∈ (S \ J).powerset, if liveFiber F J S T then 1 else 0

theorem liveFiber_insert_iff (F : Finset E → Finset E → Prop) (J S T : Finset E)
    {e : E} (he : e ∈ S) :
    liveFiber F (insert e J) S T ↔ liveFiber F J S T ∧ liveFiber F J S (insert e T) := by
  have K : S ∩ insert e J = insert e (S ∩ J) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    by_cases h : x=e
    · subst x; simp [he]
    · simp [h]
  simp only [liveFiber,K,Finset.powerset_insert,Finset.mem_union,Finset.mem_image]
  constructor
  · intro h
    exact ⟨fun C hC=>h C (Or.inl hC), fun C hC=> by
      simpa only [Finset.insert_union,Finset.union_insert] using h (insert e C) (Or.inr ⟨C,hC,rfl⟩)⟩
  · rintro ⟨h,h'⟩ C (hC|⟨D,hD,rfl⟩)
    · exact h C hC
    · simpa only [Finset.union_insert,Finset.insert_union] using h' D hD

theorem liveFiber_erase (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (J S T : Finset E) {e : E} :
    liveFiber F J S T → liveFiber F J (S.erase e) (T.erase e) := by
  intro h C hC
  have H := Finset.mem_powerset.mp hC
  have hc : e ∉ C := fun hc => (Finset.mem_erase.mp (Finset.mem_inter.mp (H hc)).1).1 rfl
  have incl : C ∈ (S ∩ J).powerset := by
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp (H hx)
    exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase h₁,h₂⟩
  simpa only [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hc] using hF S (T∪C) e (h C incl)

noncomputable def fiberKernel (F : Finset E → Finset E → Prop) (J S : Finset E) (e : E) : ℤ :=
  ∑ T ∈ (S \ insert e J).powerset,
    if liveFiber F J (S.erase e) T ∧ ¬liveFiber F J S T ∧ ¬liveFiber F J S (insert e T)
    then 1 else 0

theorem fiberKernel_nonneg (F : Finset E → Finset E → Prop) (J S : Finset E) (e : E) :
    0 ≤ fiberKernel F J S e := by
  apply Finset.sum_nonneg
  intro _ _
  split <;> omega

theorem fiberCount_insert (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (J S : Finset E) {e : E} (he : e ∈ S) (hj : e ∉ J) :
    fiberCount F (insert e J) S =
      fiberCount F J S - fiberCount F J (S.erase e) + fiberKernel F J S e := by
  have E₀ : S \ J = insert e (S \ insert e J) := by
    ext x
    by_cases hx : x=e
    · subst x; simp [he,hj]
    · simp [hx]
  have E₁ : S.erase e \ J = S \ insert e J := by
    ext x
    by_cases hx : x=e
    · subst x; simp
    · simp [hx]
  have E₂ : e ∉ S \ insert e J := by simp
  simp only [fiberCount,fiberKernel,E₁,liveFiber_insert_iff F J S _ he]
  conv_rhs => lhs; lhs; rw [E₀, Finset.sum_powerset_insert E₂]
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hn : e ∉ T := fun ht => E₂ (Finset.mem_powerset.mp hT ht)
  let a := liveFiber F J S T
  let b := liveFiber F J S (insert e T)
  let c := liveFiber F J (S.erase e) T
  have ha : a → c := by
    intro h
    simpa only [Finset.erase_eq_of_notMem hn] using liveFiber_erase F hF J S T (e:=e) h
  have hb : b → c := by
    intro h
    simpa only [Finset.erase_insert hn] using
      liveFiber_erase F hF J S (insert e T) (e:=e) h
  change (if a ∧ b then (1:ℤ) else 0) =
    ((if a then 1 else 0)+(if b then 1 else 0))-(if c then 1 else 0)
      +(if c ∧ ¬a ∧ ¬b then 1 else 0)
  by_cases h₁ : a <;> by_cases h₂ : b
  · simp [h₁,h₂,ha h₁]
  · simp [h₁,h₂,ha h₁]
  · simp [h₁,h₂,hb h₂]
  · by_cases h₃ : c <;> simp [h₁,h₂,h₃]

#print axioms fiberCount_insert
end KiwiLean.Speyer.Structure.Cells
