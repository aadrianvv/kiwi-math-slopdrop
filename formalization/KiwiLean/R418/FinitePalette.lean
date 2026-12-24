import KiwiLean.R418.Assembly
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Push


/-! R418 §§5 and 7: an upper bound uniform in every *finite* parameter
set bounds the full exterior palette. This does not assert an automorphism
fixing an infinite exterior. -/
namespace KiwiLean.R418

variable {X E α γ : Type*}

private def jointRelation (R : Finset E → Setoid X) : Setoid X where
  r x y := ∀ D, (R D).r x y
  iseqv := ⟨fun x D => (R D).refl x, fun h D => (R D).symm (h D),
    fun h k D => (R D).trans (h D) (k D)⟩

/-- Pairwise distinguishability over possibly different finite parameter
sets implies distinguishability over a *single* finite parameter set. Thus
one bound K on all finite quotients gives a K-colouring of their intersection
which detects exactly the complete exterior type. -/
theorem finite_exterior_palette (R : Finset E → Setoid X)
    (restrict : ∀ D D' : Finset E, D ⊆ D' → ∀ {x y}, (R D').r x y → (R D).r x y)
    (K : ℕ) (bound : ∀ D, ∀ f : Fin (K+1) → X,
      ∃ i j, i ≠ j ∧ (R D).r (f i) (f j)) :
    ∃ c : X → Fin K, ∀ x y, c x = c y ↔ ∀ D, (R D).r x y := by
  classical
  let Q := Quotient (jointRelation R)
  have fine (f : Fin (K+1) → X) : ∃ i j, i ≠ j ∧ ∀ D, (R D).r (f i) (f j) := by
    by_contra! hn
    have witnesses (i j : Fin (K+1)) :
        ∃ D : Finset E, i ≠ j → ¬(R D).r (f i) (f j) := by
      by_cases h : i = j
      · exact ⟨∅,fun hij => (hij h).elim⟩
      · exact (hn i j h).imp (fun _ hw _ => hw)
    choose d hd using witnesses
    let U : Finset E := Finset.univ.biUnion (fun i => Finset.univ.biUnion (d i))
    have cover (i j : Fin (K+1)) : d i j ⊆ U := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hv⟩⟩
    obtain ⟨i,j,hij,hU⟩ := bound U f
    exact hd i j hij (restrict _ _ (cover i j) hU)
  have noembed : ∀ f : Fin (K+1) → Q, ¬Function.Injective f := by
    intro f hf
    obtain ⟨i,j,hij,h⟩ := fine (fun i => (f i).out)
    have hq : Quotient.mk (jointRelation R) (f i).out =
        Quotient.mk (jointRelation R) (f j).out := Quotient.sound h
    exact hij (hf (by simpa only [Quotient.out_eq] using hq))
  have : Finite Q := not_infinite_iff_finite.mp (by
    intro hinf
    let : Infinite Q := hinf
    exact (noembed (fun i => Infinite.natEmbedding Q i.val))
      ((Infinite.natEmbedding Q).injective.comp Fin.val_injective))
  let : Fintype Q := Fintype.ofFinite _
  have small : Fintype.card Q ≤ K := by
    by_contra! h
    let f := (Fin.castLEEmb h).trans (Fintype.equivFin Q).symm.toEmbedding
    exact noembed f f.injective
  let e := (Fintype.equivFin Q).toEmbedding.trans (Fin.castLEEmb small)
  refine ⟨fun x => e (Quotient.mk (jointRelation R) x), fun x y => ?_⟩
  exact e.injective.eq_iff.trans Quotient.eq

/-- Two indexed tuples lie in the same pointwise-stabilizer orbit of D. -/
def MatchOrbit (G : Subgroup (Equiv.Perm α)) (D : Finset α) (x y : γ → α) : Prop :=
  ∃ g ∈ G, (∀ a ∈ D, g a = a) ∧ ∀ i, g (x i) = y i

theorem MatchOrbit.refl (G : Subgroup (Equiv.Perm α)) (D : Finset α) (x : γ → α) :
    MatchOrbit G D x x := ⟨1,G.one_mem,by simp,by simp⟩

theorem MatchOrbit.symm {G : Subgroup (Equiv.Perm α)} {D : Finset α} {x y : γ → α}
    (h : MatchOrbit G D x y) : MatchOrbit G D y x := by
  obtain ⟨g,hg,hD,hy⟩ := h
  refine ⟨g⁻¹,G.inv_mem hg,?_,?_⟩
  · intro a ha
    apply g.injective
    change g (g.symm a) = g a
    rw [Equiv.apply_symm_apply]
    exact (hD a ha).symm
  · intro i
    rw [← hy i]; simp

theorem MatchOrbit.trans {G : Subgroup (Equiv.Perm α)} {D : Finset α} {x y z : γ → α}
    (h : MatchOrbit G D x y) (k : MatchOrbit G D y z) : MatchOrbit G D x z := by
  obtain ⟨g,hg,hD,hy⟩ := h
  obtain ⟨g',hg',hD',hz⟩ := k
  exact ⟨g'*g,G.mul_mem hg' hg,fun a ha => (congrArg g' (hD a ha)).trans (hD' a ha),
    fun i => (congrArg g' (hy i)).trans (hz i)⟩

theorem MatchOrbit.mono {G : Subgroup (Equiv.Perm α)} {D D' : Finset α} {x y : γ → α}
    (sub : D ⊆ D') (h : MatchOrbit G D' x y) : MatchOrbit G D x y := by
  obtain ⟨g,hg,hfix,hmatch⟩ := h
  exact ⟨g,hg,fun a ha => hfix a (sub ha),hmatch⟩

/-- Injective n-tuples in the target patch. -/
abbrev PatchTuples (T : Set α) (n : ℕ) := {v : Fin n ↪ α // ∀ j, v j ∈ T}

/-- This is the pigeonhole formulation of the finite exterior orbit bound
on injective tuples in R418 (1); the constant must not depend on D. -/
def PatchBound (G : Subgroup (Equiv.Perm α)) (T : Set α) (n K : ℕ) : Prop :=
  ∀ D : Finset α, (∀ a ∈ D, a ∉ T) → ∀ f : Fin (K+1) → PatchTuples T n,
    ∃ i j, i ≠ j ∧ MatchOrbit G D (f i).val (f j).val

/-- Code complete exterior tuple types by at most K colours, using only
the finite exterior estimates. -/
theorem patch_palette {G : Subgroup (Equiv.Perm α)} {T : Set α} {n K : ℕ}
    (h : PatchBound G T n K) :
    ∃ c : PatchTuples T n → Fin K, ∀ x y, c x = c y ↔
      ExteriorTupleTypeEq G T x.val y.val := by
  classical
  let E := {a : α // a ∉ T}
  let inc : E ↪ α := Function.Embedding.subtype _
  let r (D : Finset E) : Setoid (PatchTuples T n) :=
    { r := fun x y => MatchOrbit G (D.map inc) x.val y.val
      iseqv := ⟨fun x => MatchOrbit.refl .., fun h => h.symm, fun h k => h.trans k⟩ }
  have bounds (D : Finset E) (f : Fin (K+1) → PatchTuples T n) :
      ∃ i j, i ≠ j ∧ (r D).r (f i) (f j) :=
    h (D.map inc) (fun a ha => by
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ha; exact v.property) f
  obtain ⟨c,hc⟩ := finite_exterior_palette r
    (fun D D' hD x y hh => MatchOrbit.mono (Finset.map_subset_map.mpr hD) hh) K bounds
  refine ⟨c,fun x y => (hc x y).trans ⟨?_,?_⟩⟩
  · intro hall D hD
    let D' : Finset E := D.attach.image (fun a => (⟨a.val,hD _ a.property⟩ : E))
    exact MatchOrbit.mono (D' := D'.map inc) (by
      intro a ha
      apply Finset.mem_map.mpr
      exact ⟨⟨a,hD a ha⟩,Finset.mem_image.mpr ⟨⟨a,ha⟩,D.mem_attach _,rfl⟩,rfl⟩) (hall D')
  · intro he D
    apply he
    intro a ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ha
    exact v.property

end KiwiLean.R418
