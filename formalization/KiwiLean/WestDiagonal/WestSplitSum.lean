import KiwiLean.WestDiagonal.WestAlphabet
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators

def westWordsFinset (s : Finset Nat) : Finset (List Nat) :=
  (s.sort (· ≤ ·)).permutations'.toFinset

theorem mem_westWordsFinset {w : List Nat} {s : Finset Nat} :
    w ∈ westWordsFinset s ↔ w.Nodup ∧ w.toFinset = s := by
  simp only [westWordsFinset,List.mem_toFinset,List.mem_permutations']
  refine ⟨fun h => ⟨h.nodup_iff.mpr (s.sort_nodup _),?_⟩,?_⟩
  · ext a
    simp [h.mem_iff]
  · rintro ⟨hN,hS⟩
    refine (List.perm_ext_iff_of_nodup hN (s.sort_nodup _)).mpr fun a => ?_
    rw [Finset.mem_sort,← hS,List.mem_toFinset]

theorem westSplit_mem {s u : Finset Nat} {m : Nat} {l r : List Nat}
    (hm : m ∉ s) (hu : u ⊆ s)
    (hl : l ∈ westWordsFinset u) (hr : r ∈ westWordsFinset (s \ u)) :
    l ++ m :: r ∈ westWordsFinset (insert m s) := by
  obtain ⟨hNL,hL⟩ := mem_westWordsFinset.mp hl
  obtain ⟨hNR,hR⟩ := mem_westWordsFinset.mp hr
  have hL' (a) : a ∈ l ↔ a ∈ u := by rw [← hL,List.mem_toFinset]
  have hR' (a) : a ∈ r ↔ a ∈ s \ u := by rw [← hR,List.mem_toFinset]
  refine mem_westWordsFinset.mpr ⟨List.nodup_append'.mpr ⟨hNL,?_,?_⟩,?_⟩
  · exact List.nodup_cons.mpr ⟨fun h => hm (Finset.mem_sdiff.mp ((hR' m).mp h)).1,hNR⟩
  · intro a ha hb
    have hu' := (hL' a).mp ha
    rcases List.mem_cons.mp hb with rfl | hr
    · exact hm (hu hu')
    · exact (Finset.mem_sdiff.mp ((hR' a).mp hr)).2 hu'
  · ext a
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,hL',hR',Finset.mem_sdiff,
      Finset.mem_insert]
    constructor
    · rintro (ha | ha | ha)
      · exact Or.inr (hu ha)
      · exact Or.inl ha
      · exact Or.inr ha.1
    · rintro (ha | ha)
      · exact Or.inr (Or.inl ha)
      · by_cases H : a ∈ u
        · exact Or.inl H
        · exact Or.inr (Or.inr ⟨ha,H⟩)

theorem westSplit_surject {s : Finset Nat} {m : Nat} (hm : m ∉ s)
    {w : List Nat} (hw : w ∈ westWordsFinset (insert m s)) :
    ∃ (l r : List Nat), w = l ++ m :: r ∧ l.toFinset ⊆ s ∧
      l ∈ westWordsFinset l.toFinset ∧ r ∈ westWordsFinset (s \ l.toFinset) := by
  obtain ⟨hN,hS⟩ := mem_westWordsFinset.mp hw
  have hM : m ∈ w := by simp [← List.mem_toFinset,hS]
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hM
  obtain ⟨hNL,hNMr,hdis⟩ := List.nodup_append'.mp hN
  obtain ⟨hNR',hNR⟩ := List.nodup_cons.mp hNMr
  have hL : l.toFinset ⊆ s := by
    intro a ha
    have hl := List.mem_toFinset.mp ha
    have hw : a ∈ insert m s := by rw [← hS,List.mem_toFinset]; exact List.mem_append_left _ hl
    have haM : a ≠ m := fun e => hdis hl (by simp [e])
    exact (Finset.mem_insert.mp hw).resolve_left haM
  refine ⟨l,r,rfl,hL,mem_westWordsFinset.mpr ⟨hNL,rfl⟩,mem_westWordsFinset.mpr ⟨hNR,?_⟩⟩
  ext a
  simp only [List.mem_toFinset,Finset.mem_sdiff]
  constructor
  · intro ha
    have hw : a ∈ insert m s := by rw [← hS,List.mem_toFinset]; simp [ha]
    have haM : a ≠ m := fun e => hNR' (e ▸ ha)
    exact ⟨(Finset.mem_insert.mp hw).resolve_left haM,fun hb => hdis hb (by simp [ha])⟩
  · rintro ⟨hs,hn⟩
    have hW : a ∈ l ++ m :: r := by rw [← List.mem_toFinset,hS]; simp [hs]
    have haM : a ≠ m := fun e => hm (e ▸ hs)
    simpa [List.mem_append,List.mem_cons,hn,haM] using hW

theorem westSplit_sum {R : Type*} [AddCommMonoid R] (F : List Nat → R)
    {s : Finset Nat} {m : Nat} (hm : m ∉ s) :
    ∑ w ∈ westWordsFinset (insert m s), F w =
    ∑ u ∈ s.powerset, ∑ l ∈ westWordsFinset u, ∑ r ∈ westWordsFinset (s \ u),
      F (l ++ m :: r) := by
  simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun i _ => i.2.1 ++ m :: i.2.2)
  · intro ⟨u,l,r⟩ hi
    simp only [Finset.mem_sigma,Finset.mem_product,Finset.mem_powerset] at hi
    exact westSplit_mem hm hi.1 hi.2.1 hi.2.2
  · intro ⟨u,l,r⟩ h₁ ⟨v,a,b⟩ h₂ h
    simp only [Finset.mem_sigma,Finset.mem_product,Finset.mem_powerset] at h₁ h₂
    change l ++ m :: r = a ++ m :: b at h
    have hNL := (mem_westWordsFinset.mp h₁.2.1).2
    have hNR := (mem_westWordsFinset.mp h₁.2.2).2
    have hmL : m ∉ l := fun e => hm (h₁.1 (hNL ▸ List.mem_toFinset.mpr e))
    have hmR : m ∉ r := fun e => hm ((Finset.mem_sdiff.mp (hNR ▸ List.mem_toFinset.mpr e)).1)
    obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem hmL hmR).mp h
    have e : u = v := hNL.symm.trans (mem_westWordsFinset.mp h₂.2.1).2
    subst v
    rfl
  · intro w hw
    obtain ⟨l,r,rfl,hl,hl',hr⟩ := westSplit_surject hm hw
    exact ⟨⟨l.toFinset,l,r⟩,by simp [hl,hl',hr],rfl⟩
  · intros
    rfl

#print axioms westSplit_sum
end KiwiLean.Wave56_7
