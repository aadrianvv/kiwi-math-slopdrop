import KiwiLean.PavingExtremal.Wave49_1Hyperplanes
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.IndepAxioms

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}

theorem finset_exchange (P : Hyperplanes E r) (hr : 2≤r) {S T : Finset E}
    (hS : S∈bases P) (hT : T∈bases P) {a : E} (haS : a∈S) (haT : a∉T) :
    ∃ b∈T, b∉S ∧ insert b (S.erase a) ∈ bases P := by
  obtain ⟨hSc,_⟩ := (mem_bases P S).mp hS
  obtain ⟨hTc,hnT⟩ := (mem_bases P T).mp hT
  let U := S.erase a
  have hU : U.card = r-1 := by simp [U,Finset.card_erase_of_mem haS,hSc]
  obtain ⟨F,hF,hUF⟩ := P.cover_small U hU
  by_contra! no
  apply hnT F hF
  intro b hb
  by_cases hbS : b∈S
  · exact hUF (Finset.mem_erase.mpr ⟨fun h => haT (h ▸ hb),hbS⟩)
  have hbU : b∉U := fun h => hbS (Finset.mem_erase.mp h).2
  have hcard : (insert b U).card=r := by rw [Finset.card_insert_of_notMem hbU,hU]; omega
  have hh := no b hb hbS
  rw [mem_bases] at hh
  push Not at hh
  obtain ⟨G,hG,hUG⟩ := hh hcard
  have hEq := small_unique P hr U (le_of_eq hU.symm) F G hF hG hUF
    (fun _ h => hUG (Finset.mem_insert_of_mem h))
  exact hEq ▸ hUG (Finset.mem_insert_self _ _)

theorem small_extends (P : Hyperplanes E r) (hr : 2≤r) (hN : 2≤Fintype.card E)
    (U : Finset E) (hU : U.card=r-1) : ∃ B∈bases P, U⊆B := by
  obtain ⟨F,hF,hUF⟩ := P.cover_small U hU
  have hU' : F.card < (Finset.univ : Finset E).card := by
    rw [Finset.card_univ]
    have := P.coloopless F hF
    omega
  obtain ⟨b,_,hbF⟩ := Finset.exists_mem_notMem_of_card_lt_card hU'
  have hbU : b∉U := fun h => hbF (hUF h)
  refine ⟨insert b U,(mem_bases P _).mpr ⟨?_,?_⟩,Finset.subset_insert _ _⟩
  · rw [Finset.card_insert_of_notMem hbU,hU]; omega
  · intro G hG hsub
    have hEq := small_unique P hr U (le_of_eq hU.symm) F G hF hG hUF
      (fun _ h => hsub (Finset.mem_insert_of_mem h))
    exact hbF (hEq ▸ hsub (Finset.mem_insert_self _ _))

def isBaseSet (P : Hyperplanes E r) (B : Set E) : Prop :=
  ∃ Q ∈ bases P, (Q : Set E)=B

theorem isBaseSet_exchange (P : Hyperplanes E r) (hr : 2≤r) :
    Matroid.ExchangeProperty (isBaseSet P) := by
  rintro _ _ ⟨S,hS,rfl⟩ ⟨T,hT,rfl⟩ a ⟨ha,ha'⟩
  obtain ⟨b,hb,hb',hba⟩ := finset_exchange P hr hS hT ha ha'
  refine ⟨b,⟨hb,hb'⟩,insert b (S.erase a),hba,?_⟩
  ext e
  simp [and_comm]

noncomputable def toMatroid (P : Hyperplanes E r) (hr : 2≤r) (hN : r≤Fintype.card E) :
    Matroid E :=
  Matroid.ofExistsFiniteIsBase Set.univ (isBaseSet P) (by
    have hh : r-1≤(Finset.univ : Finset E).card := by rw [Finset.card_univ]; omega
    obtain ⟨U,_,hc⟩ := Finset.exists_subset_card_eq hh
    obtain ⟨B,hB,_⟩ := small_extends P hr (by omega) U hc
    exact ⟨B,⟨B,hB,rfl⟩,B.finite_toSet⟩)
    (isBaseSet_exchange P hr) (fun _ _ => Set.subset_univ _)

theorem isBase_toMatroid (P : Hyperplanes E r) (hr : 2≤r) (hN : r≤Fintype.card E)
    (B : Finset E) : (toMatroid P hr hN).IsBase B ↔ B∈bases P := by
  change isBaseSet P B ↔ _
  constructor
  · rintro ⟨Q,hQ,h⟩
    exact (Finset.coe_injective h) ▸ hQ
  · exact fun h => ⟨B,h,rfl⟩

#print axioms isBase_toMatroid
end KiwiLean.Wave49_1
