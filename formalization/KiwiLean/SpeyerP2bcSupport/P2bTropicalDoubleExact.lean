module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalDoubleExistence

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem diagonalIndep_comap_subtype (M : Matroid E) {I : Set E} (hI : diagonalDilworthIndep M I) :
    let N := M.comap (Subtype.val : I→E)
    N.E=univ ∧ diagonalDilworthIndep N N.E := by
  intro N
  have hN : N.E=univ := by ext i; simp [N,comap_ground_eq,hI.1 i.property]
  refine ⟨hN,Subset.rfl,?_⟩
  intro Y hY hm
  let f : I→E := Subtype.val
  have hi : f '' Y⊆I := by rintro _ ⟨i,hi,rfl⟩; exact i.property
  have hh := hI.2 (f '' Y) hi (hm.image f)
  have hc : zCard (f '' Y)=zCard Y := by rw [zCard_ncard,zCard_ncard,ncard_image_of_injective _ Subtype.val_injective]
  have hr : zRank N Y=zRank M (f '' Y) := by simp [zRank,N,f,eRk_comap]
  rw [hr]
  rwa [hc] at hh

theorem diagonalIndependent_tropical_realization (M : Matroid E) {I : Set E}
    (hI : diagonalDilworthIndep M I) (w₁ w₂ : E→ℝ) :
    ∃ p : E→ℝ, I⊆tropicalLabel M w₁ p∩tropicalLabel M w₂ p := by
  let N := M.comap (Subtype.val : I→E)
  have hN := diagonalIndep_comap_subtype M hI
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨p,hp⟩ := diagIndependent_ground_tropical_realization N hN.1 hN.2
    (w₁ ∘ Subtype.val) (w₂ ∘ Subtype.val)
  let a := ∑ i : I, (|p i|+|w₁ i.val|+|w₂ i.val|)
  let q (j : E) := if hj : j∈I then p ⟨j,hj⟩ else -a-|w₁ j|-|w₂ j|-1
  have low (i : I) : -a≤p i+w₁ i.val ∧ -a≤p i+w₂ i.val := by
    have H := Finset.single_le_sum (f:=fun i : I=>|p i|+|w₁ i.val|+|w₂ i.val|)
      (fun j _=>by positivity) (Finset.mem_univ i)
    change |p i|+|w₁ i.val|+|w₂ i.val|≤a at H
    constructor <;> linarith [neg_abs_le (p i),neg_abs_le (w₁ i.val),neg_abs_le (w₂ i.val),
      abs_nonneg (w₁ i.val),abs_nonneg (w₂ i.val)]
  have out (j : E) (hj : j∉I) : q j+w₁ j < -a ∧ q j+w₂ j < -a := by
    simp only [q,dite_eq_right hj]
    constructor <;> linarith [le_abs_self (w₁ j),le_abs_self (w₂ j),abs_nonneg (w₁ j),abs_nonneg (w₂ j)]
  have one (w : E→ℝ) (i : I) (hlo : -a≤p i+w i.val)
      (ho : ∀ j∉I,q j+w j < -a)
      (hh : i∈tropicalLabel N (w ∘ Subtype.val) p) : i.val∈tropicalLabel M w q := by
    refine ⟨hI.1 i.property,?_⟩
    have W : higherCoordinates M w q i.val =
      Subtype.val '' higherCoordinates N (w ∘ Subtype.val) p i := by
      ext j
      constructor
      · intro hj
        have hji : j∈I := by
          by_contra hn
          have HH := hj.2
          change q i.val+w i.val < q j+w j at HH
          rw [show q i.val=p i by simp [q,i.property]] at HH
          exact (not_lt_of_ge hlo) (HH.trans (ho j hn))
        refine ⟨⟨j,hji⟩,⟨hN.1 ▸ mem_univ _,?_⟩,rfl⟩
        have H := hj.2
        change q i.val+w i.val < q j+w j at H
        simpa [q,i.property,hji] using H
      · rintro ⟨j,hj,rfl⟩
        refine ⟨hI.1 j.property,?_⟩
        simpa [q,i.property,j.property] using hj.2
    intro hin
    apply hh.2
    rw [show N=M.comap (Subtype.val : I→E) from rfl,comap_closure_eq]
    exact W ▸ hin
  refine ⟨q,?_⟩
  intro i hi
  let j : I := ⟨i,hi⟩
  exact ⟨one w₁ j (low j).1 (fun k hk=>(out k hk).1) (hp j).1,
    one w₂ j (low j).2 (fun k hk=>(out k hk).2) (hp j).2⟩

theorem diagonalIndependent_iff_tropical_realization (M : Matroid E) (I : Set E) (w₁ w₂ : E→ℝ)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) :
    diagonalDilworthIndep M I ↔ ∃ p : E→ℝ, I⊆tropicalLabel M w₁ p∩tropicalLabel M w₂ p := by
  constructor
  · intro h
    exact diagonalIndependent_tropical_realization M h w₁ w₂
  · rintro ⟨p,hp⟩
    exact diagonalDilworthIndep_subset (tropical_double_is_dilworth_independent M w₁ w₂ p hgen) hp

#print axioms diagonalIndependent_iff_tropical_realization
end KiwiLean.Speyer.Structure.Penultimate
