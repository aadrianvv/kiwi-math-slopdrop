module
public import KiwiLean.Wave50_8BlockWord
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.SetTheory.Cardinal.Finite

/-! The inverse word lists positions in increasing order of their permutation values.
Each constraint on adjacent positions is a pairwise ordering requirement on this list. -/
@[expose] public section
namespace KiwiLean.Wave50_8
open Equiv

def respects (I : ℕ → Prop) (a b : ℕ) : Prop :=
  (b+1=a → I a) ∧ (a+1=b → ¬ I b)

theorem inverseWord_perm {n : ℕ} (p : Perm (Fin n)) :
    (inverseWord p).Perm (List.range n) := by
  have e : List.ofFn (fun i : Fin n => i.val) = List.range n := by
    apply List.ext_getElem <;> simp
  rw [←e]
  exact Equiv.Perm.ofFn_comp_perm p.symm Fin.val

theorem pairwise_inverseWord {n : ℕ} (I : ℕ → Prop) (p : Perm (Fin n)) :
    (inverseWord p).Pairwise (respects I) ↔ HasCuts I p := by
  rw [inverseWord,List.pairwise_ofFn]
  constructor
  · intro h i j ij
    constructor
    · intro hlt
      have hh := (h hlt).1
      simp only [Equiv.symm_apply_apply] at hh
      exact hh ij
    · intro hj
      by_contra! contra
      have ne : i ≠ j := fun he => by rw [he] at ij; omega
      have hh := (h (lt_of_le_of_ne contra (fun he => ne (p.injective he)))).2
      simp only [Equiv.symm_apply_apply] at hh
      exact hh ij hj
  · intro h i j ltij
    have hle : p (p.symm i) < p (p.symm j) := by simpa
    exact ⟨fun he => (h _ _ he).mp hle, fun he hj => hle.asymm ((h _ _ he).mpr hj)⟩

theorem inverseWord_surjective {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range n)) :
    ∃ p : Perm (Fin n), inverseWord p = w := by
  have hl : w.length = n := by simpa using hw.length_eq
  let f (i : Fin n) : Fin n := ⟨w.get (Fin.cast hl.symm i),
    List.mem_range.mp (hw.mem_iff.mp (w.get_mem _))⟩
  have inj : Function.Injective f := by
    intro i j he
    have e := (hw.nodup_iff.mpr List.nodup_range).get_inj_iff.mp (congrArg Fin.val he)
    exact Fin.ext (congrArg (fun i : Fin w.length => i.val) e)
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  refine ⟨e.symm,?_⟩
  apply List.ext_getElem
  · simpa [inverseWord] using hl.symm
  · intro i hi hw'
    simp [inverseWord, e, f]

noncomputable def beta (n : ℕ) (I : Finset ℕ) : ℕ :=
  Nat.card {p : Perm (Fin n) // HasCuts (· ∈ I) p}

noncomputable def betaCycle (n : ℕ) (I : Finset ℕ) : ℕ :=
  Nat.card {p : Perm (Fin n) // p.IsCycleOn Set.univ ∧ HasCuts (· ∈ I) p}

noncomputable def inverseWordsEquiv (n : ℕ) (I : ℕ → Prop) :
    {p : Perm (Fin n) // HasCuts I p} ≃
      {w : List ℕ // w.Perm (List.range n) ∧ w.Pairwise (respects I)} := by
  refine Equiv.ofBijective (fun p => ⟨inverseWord p.val,
    inverseWord_perm _, (pairwise_inverseWord I _).mpr p.property⟩) ⟨?_,?_⟩
  · intro p q he
    exact Subtype.ext (inverseWord_injective (congrArg Subtype.val he))
  · rintro ⟨w,hw,hr⟩
    obtain ⟨p,rfl⟩ := inverseWord_surjective hw
    exact ⟨⟨p,(pairwise_inverseWord I p).mp hr⟩,rfl⟩

theorem beta_pos (n : ℕ) (I : Finset ℕ) : 0 < beta n I := by
  obtain ⟨p,hp⟩ := exists_hasCuts n (· ∈ I)
  let : Nonempty {p : Perm (Fin n) // HasCuts (· ∈ I) p} := ⟨p,hp⟩
  exact Nat.card_pos

#print axioms inverseWordsEquiv
end KiwiLean.Wave50_8
