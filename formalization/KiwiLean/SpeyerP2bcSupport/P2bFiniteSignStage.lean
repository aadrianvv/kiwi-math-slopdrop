module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignInjectivity
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignMayerVietoris

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical
variable {E : Type*} [DecidableEq E]

def stageFace (F : Finset E → Finset E → Prop) (J T S : Finset E) :=
  liveFiber F J S ((T \ J) ∩ S)

theorem stageFace_down {F : Finset E → Finset E → Prop}
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (J T : Finset E) {S R : Finset E} (h : R ⊆ S) :
    stageFace F J T S → stageFace F J T R := by
  induction S using Finset.strongInduction generalizing R with
  | H S ih =>
    intro H
    by_cases hEq : R = S
    · simpa only [hEq] using H
    have Hlt : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨h,hEq⟩
    obtain ⟨e,he,hn⟩ := Finset.exists_of_ssubset Hlt
    apply ih (S.erase e) (Finset.erase_ssubset he) (Finset.subset_erase.mpr ⟨h,hn⟩)
    have H' := liveFiber_erase F hF J S ((T \ J) ∩ S) (e:=e) H
    have key : (((T \ J) ∩ S).erase e) = (T \ J) ∩ S.erase e := by
      ext i
      simp only [Finset.mem_erase,Finset.mem_inter]; tauto
    rw [key] at H'
    exact H'

theorem stageFace_eq_inter (F : Finset E → Finset E → Prop)
    (J T : Finset E) (e : E) (hj : e ∉ J) (ht : e ∉ T) :
    stageFace F (insert e J) T =
      interFamily (stageFace F J T) (stageFace F J (insert e T)) := by
  funext S
  apply propext
  have K : (T \ insert e J) ∩ S = (T \ J) ∩ S := by
    ext x; by_cases h : x=e
    · subst x; simp [ht]
    · simp [h]
  unfold stageFace interFamily
  dsimp only
  rw [K]
  by_cases he : e ∈ S
  · have L : (insert e T \ J) ∩ S = insert e ((T \ J) ∩ S) := by
      ext x; by_cases h : x=e
      · subst x; simp [hj,he]
      · simp [h]
    rw [L,liveFiber_insert_iff F J S _ he]
  · have L : (insert e T \ J) ∩ S = (T \ J) ∩ S := by
      ext x; by_cases h : x=e
      · subst x; simp [he]
      · simp [h]
    have Q : S ∩ insert e J = S ∩ J := by
      ext x; by_cases h : x=e
      · subst x; simp [he]
      · simp [h]
    simp [L,liveFiber,Q]

theorem stageFace_union_cone (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = c S)
    (J T : Finset E) (e : E) (hj : e ∉ J) (ht : e ∉ T) (S : Finset E) :
    unionFamily (stageFace F J T) (stageFace F J (insert e T)) S →
    unionFamily (stageFace F J T) (stageFace F J (insert e T)) (insert e S) := by
  intro H
  by_cases he : e ∈ S
  · rwa [Finset.insert_eq_of_mem he]
  have K : (insert e T \ J) ∩ S = (T \ J) ∩ S := by
    ext x; by_cases h : x=e
    · subst x; simp [he]
    · simp [h]
  have L : (T \ J) ∩ insert e S = (T \ J) ∩ S := by
    ext x; by_cases h : x=e
    · subst x; simp [ht]
    · simp [h]
  have Q : (insert e T \ J) ∩ insert e S = insert e ((T \ J) ∩ S) := by
    ext x; by_cases h : x=e
    · subst x; simp [hj]
    · simp [h]
  unfold unionFamily stageFace at *
  rw [K,or_self] at H
  rw [L,Q]
  apply no_double_killed_fiber F hF c h₀ h₁ (Finset.mem_insert_self _ _) hj
  · intro i hi
    have ⟨hit,his⟩ := Finset.mem_inter.mp hi
    have ⟨hit',hij⟩ := Finset.mem_sdiff.mp hit
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem his,
      fun v => (Finset.mem_insert.mp v).elim (fun eq=>ht (eq ▸ hit')) hij⟩
  · rwa [Finset.erase_insert he]

theorem concentrated_family_congr {F G : Finset E → Prop} (H : F=G)
    (df : ∀ {S T}, T ⊆ S → F S → F T) (dg : ∀ {S T}, T ⊆ S → G S → G T)
    (r : ℕ) : concentratedCochain F df r → concentratedCochain G dg r := by
  subst G
  exact id

theorem stage_concentrated_of_insert (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = c S)
    (J : Finset E) (e : E) (hj : e ∉ J) (r : ℕ)
    (H : ∀ T, concentratedCochain (stageFace F (insert e J) T)
      (stageFace_down hF (insert e J) T) r) :
    ∀ T, concentratedCochain (stageFace F J T) (stageFace_down hF J T) r := by
  have K (T : Finset E) (ht : e ∉ T) :
      concentratedCochain (stageFace F J T) (stageFace_down hF J T) r ∧
      concentratedCochain (stageFace F J (insert e T)) (stageFace_down hF J (insert e T)) r := by
    let A := stageFace F J T
    let B := stageFace F J (insert e T)
    have da : ∀ {S U}, U⊆S → A S → A U := stageFace_down hF J T
    have db : ∀ {S U}, U⊆S → B S → B U := stageFace_down hF J (insert e T)
    have hi : concentratedCochain (interFamily A B) (interFamily_down da db) r :=
      concentrated_family_congr (stageFace_eq_inter F J T e hj ht) _ _ r (H T)
    have cone := stageFace_union_cone F hF c h₀ h₁ J T e hj ht
    refine ⟨concentrated_of_inter_and_cone da db e cone r hi,?_⟩
    apply concentrated_of_inter_and_cone db da e
    · intro S h
      exact (cone S h.symm).symm
    · exact concentrated_family_congr (funext fun _ => propext and_comm) _ _ r hi
  intro T
  by_cases ht : e ∈ T
  · have Ht := (K (T.erase e) (Finset.notMem_erase _ _)).2
    simpa only [Finset.insert_erase ht] using Ht
  · exact (K T ht).1

theorem stage_concentrated_at_empty [Fintype E] (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = c S)
    (r : ℕ)
    (H : ∀ T, concentratedCochain (stageFace F Finset.univ T)
      (stageFace_down hF Finset.univ T) r) :
    ∀ T, concentratedCochain (stageFace F ∅ T) (stageFace_down hF ∅ T) r := by
  have aux (R : Finset E) :
      ∀ T, concentratedCochain (stageFace F (Finset.univ \ R) T)
        (stageFace_down hF (Finset.univ \ R) T) r := by
    induction R using Finset.induction_on with
    | empty => simpa only [Finset.sdiff_empty] using H
    | @insert e R he ih =>
      have mem : e ∉ Finset.univ \ insert e R := by simp
      have eq : insert e (Finset.univ \ insert e R) = Finset.univ \ R := by
        ext i; by_cases h : i = e
        · subst i; simp [he]
        · simp [h]
      apply stage_concentrated_of_insert F hF c h₀ h₁ _ e mem
      simpa only [eq] using ih
  simpa only [Finset.sdiff_self] using aux Finset.univ

#print axioms stageFace_eq_inter
#print axioms stageFace_union_cone
#print axioms stage_concentrated_at_empty
end KiwiLean.Speyer.Structure.Cells
