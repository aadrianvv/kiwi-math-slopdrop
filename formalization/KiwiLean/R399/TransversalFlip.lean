import KiwiLean.R399.Traces
import KiwiLean.R399.FirmReach

/-!
# R399: the transversal flip, Drabik et al., Lemma 5.2

For each refined block pair, leave no residual pair which fails to be
close in some original flip. This is possible because two such failures
on the same block pair cannot have different original adjacencies.
To see this, compare the two cross bits. When they coincide, use the
opposite pair as the middle edge of a three-step walk. When they differ,
one transverse test gives the middle vertex of a two-step connection
between the sources or the targets. Within a single old block that
test can be the second endpoint itself, using a stationary step.

This proves the existence assertion with distance 3, hence also 6.
No polynomial-time complexity assertion is made here.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C : Type*}

/-- The S-refinement splits each P-block by traces on representatives
outside that block. -/
def refined (row : V → V → Prop) (P : V → C) (S : Finset V) (u : V) :
    C × Finset V :=
  (P u,trace row (S.filter fun s => P s ≠ P u) u)

/-- A symmetric flip bit constant on ordered block pairs. -/
def BlockFlip (P : V → C) (g : V → V → Prop) : Prop :=
  (∀ x y, g x y = g y x) ∧
  ∀ x y x' y', P x = P x' → P y = P y' → g x y = g x' y'

/-- The open neighborhood after flipping; diagonal pairs are excluded. -/
def flipNeighbors [Fintype V] [DecidableEq V] (row g : V → V → Prop) (x : V) : Finset V :=
  univ.filter fun y => x ≠ y ∧ row x y ≠ g x y

theorem mem_flipNeighbors [Fintype V] [DecidableEq V] {row g : V → V → Prop} {x y : V} :
    y ∈ flipNeighbors row g x ↔ x ≠ y ∧ row x y ≠ g x y := by
  simp [flipNeighbors]

namespace Transversal

variable {row : V → V → Prop} {P : V → C} {S : Finset V}

theorem old_label {u w : V} (h : refined row P S u = refined row P S w) :
    P u = P w := congrArg Prod.fst h

private theorem test {u w : V} (h : refined row P S u = refined row P S w)
    (hs : ∀ u, ∃ s ∈ S, P s = P u) (v : V) :
    ∃ t, P t = P v ∧ (t = w ∨ row u t = row w t) := by
  by_cases hp : P w = P v
  · exact ⟨w,hp,Or.inl rfl⟩
  obtain ⟨t,ht,he⟩ := hs v
  have hh : trace row (S.filter fun s => P s ≠ P w) u =
      trace row (S.filter fun s => P s ≠ P w) w := by
    have H := congrArg Prod.snd h
    change trace row (S.filter fun s => P s ≠ P u) u = _ at H
    rwa [old_label h] at H
  exact ⟨t,he,Or.inr ((agree_iff_trace row).mpr hh t
    (mem_filter.mpr ⟨ht,fun h' => hp (h'.symm.trans he)⟩))⟩

/-- A closed step either stays put or uses a genuine edge. -/
private def Step (row g : V → V → Prop) (x y : V) : Prop :=
  x = y ∨ row x y ≠ g x y

private def Short (row g : V → V → Prop) (u v : V) : Prop :=
  ∃ x y, Step row g u x ∧ Step row g x y ∧ Step row g y v

private theorem step_symm (hsym : ∀ ⦃u v⦄, row u v → row v u)
    {g : V → V → Prop} (hg : BlockFlip P g) {x y : V}
    (h : Step row g x y) : Step row g y x := by
  rcases h with he | he
  · exact Or.inl he.symm
  · exact Or.inr (by rw [hg.1 y x,propext (show row y x ↔ row x y from ⟨fun h => hsym h,fun h => hsym h⟩)]; exact he)

private theorem short_symm (hsym : ∀ ⦃u v⦄, row u v → row v u)
    {g : V → V → Prop} (hg : BlockFlip P g) {x y : V}
    (h : Short row g x y) : Short row g y x := by
  obtain ⟨u,v,h₁,h₂,h₃⟩ := h
  exact ⟨v,u,step_symm hsym hg h₃,step_symm hsym hg h₂,step_symm hsym hg h₁⟩

private theorem bit {g : V → V → Prop} {u v : V}
    (h : ¬Short row g u v) : g u v = row u v := by
  by_contra he
  exact h ⟨u,u,Or.inl rfl,Or.inl rfl,Or.inr (Ne.symm he)⟩

/-- With opposite bad bits on uv and wz, if the crossed pairs uz,wv
have different colors, then the common transverse test on u,w or v,z
supplies a short walk. -/
private theorem mixed {u v w z : V}
    (hs : ∀ u, ∃ s ∈ S, P s = P u)
    (hsym : ∀ ⦃u v⦄, row u v → row v u)
    (hx : refined row P S u = refined row P S w)
    {g f : V → V → Prop} (hg : BlockFlip P g) (hf : BlockFlip P f)
    (he : g u v ≠ f w z) (hu : ¬Short row g u v) (hw : ¬Short row f w z)
    (h₁ : Step row g w v) (h₂ : Step row f u z)
    (hy : P v = P z) : False := by
  obtain ⟨t,ht,h⟩ := test hx hs v
  have hxt : P u = P w := old_label hx
  by_cases hut : row u t = g u v
  · apply hw
    refine ⟨t,u,?_,step_symm hsym hf (Or.inr ?_),h₂⟩
    · rcases h with rfl | hh
      · exact Or.inl rfl
      · exact Or.inr (by rw [← hh,hut,hf.2 w t w z rfl (ht.trans hy)]; exact he)
    · rw [hut,hf.2 u t w z hxt (ht.trans hy)]
      exact he
  · apply hu
    refine ⟨t,w,Or.inr ?_,step_symm hsym hg ?_,h₁⟩
    · rw [hg.2 u t u v rfl ht]
      exact hut
    · rcases h with rfl | hh
      · exact Or.inl rfl
      · exact Or.inr (by rw [← hh,hg.2 w t u v hxt.symm ht]; exact hut)

private theorem agree_bad {u v w z : V}
    (hs : ∀ u, ∃ s ∈ S, P s = P u)
    (hsym : ∀ ⦃u v⦄, row u v → row v u)
    (hx : refined row P S u = refined row P S w)
    (hy : refined row P S v = refined row P S z)
    {g f : V → V → Prop} (hg : BlockFlip P g) (hf : BlockFlip P f)
    (hu : ¬Short row g u v) (hw : ¬Short row f w z) :
    row u v = row w z := by
  rw [← bit hu,← bit hw]
  by_contra he
  have hp := old_label hx
  have hq := old_label hy
  have alt (x y : V) (hpx : P u = P x) (hpy : P v = P y) :
      Step row g x y ∨ Step row f x y := by
    by_cases h : row x y = g x y
    · refine Or.inr (Or.inr ?_)
      rw [h,← hg.2 u v x y hpx hpy,hf.2 x y w z (hpx.symm.trans hp) (hpy.symm.trans hq)]
      exact he
    · exact Or.inl (Or.inr h)
  rcases alt w v hp rfl with hr | hb
  · rcases alt u z rfl hq with hr' | hb'
    · apply hu
      refine ⟨z,w,hr',step_symm hsym hg (Or.inr ?_),hr⟩
      rw [← bit hw,← hg.2 u v w z hp hq]
      exact Ne.symm he
    · exact mixed hs hsym hx hg hf he hu hw hr hb' hq
  · rcases alt u z rfl hq with hr' | hb'
    · refine mixed hs hsym hy hg hf ?_ (fun h => hu (short_symm hsym hg h))
        (fun h => hw (short_symm hsym hf h)) (step_symm hsym hg hr')
        (step_symm hsym hf hb) hp
      rw [hg.1 v u,hf.1 z w]
      exact he
    · apply hw
      refine ⟨v,u,hb,step_symm hsym hf (Or.inr ?_),hb'⟩
      rw [← bit hu,hf.2 u v w z hp hq]
      exact he

private theorem to_reach [Fintype V] [DecidableEq V] {g : V → V → Prop} {u v : V}
    (h : Short row g u v) : v ∈ closedReach (flipNeighbors row g) u 3 := by
  have move {x y : V} (hs : Step row g x y) :
      y ∈ insert x (flipNeighbors row g x) := by
    by_cases he : x = y
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert_of_mem (mem_flipNeighbors.mpr ⟨he,hs.resolve_left he⟩)
  obtain ⟨x,y,h₁,h₂,h₃⟩ := h
  exact mem_biUnion.mpr ⟨y,mem_biUnion.mpr ⟨x,
    mem_biUnion.mpr ⟨u,mem_singleton_self _,move h₁⟩,move h₂⟩,move h₃⟩

/-- Predict one exactly when some pair of this refined block pair has
adjacency one and can fail the short-distance test in an old flip.
The agreement lemma makes this a consistent prediction. -/
private def chooseBit (row : V → V → Prop) (P : V → C) (S : Finset V) (u v : V) : Prop :=
  ∃ w z, refined row P S u = refined row P S w ∧
    refined row P S v = refined row P S z ∧ row w z ∧
    ∃ g, BlockFlip P g ∧ ¬Short row g w z

private theorem flipBit (P : V → C) (S : Finset V)
    (hsym : ∀ ⦃u v⦄, row u v → row v u) :
    BlockFlip (refined row P S) (chooseBit row P S) := by
  have hs (u v : V) (h : chooseBit row P S u v) : chooseBit row P S v u := by
    obtain ⟨w,z,hw,hz,h₁,g,hg,h₂⟩ := h
    exact ⟨z,w,hz,hw,hsym h₁,g,hg,fun h => h₂ (short_symm hsym hg h)⟩
  refine ⟨fun x y => propext ⟨hs x y,hs y x⟩,?_⟩
  intro x y x' y' hx hy
  unfold chooseBit
  rw [hx,hy]

/-- Every residual edge has distance at most three in every P-flip. -/
theorem exists_short_flip [Fintype V] [DecidableEq V]
    (row : V → V → Prop) (P : V → C) (S : Finset V)
    (hs : ∀ u, ∃ s ∈ S, P s = P u) (hsym : ∀ ⦃u v⦄, row u v → row v u) :
    ∃ f, BlockFlip (refined row P S) f ∧
      ∀ u v, row u v ≠ f u v → ∀ g, BlockFlip P g →
        v ∈ closedReach (flipNeighbors row g) u 3 := by
  refine ⟨chooseBit row P S,flipBit P S hsym,?_⟩
  intro u v hn g hg
  apply to_reach
  by_contra hu
  apply hn
  apply propext
  constructor
  · intro h
    exact ⟨u,v,rfl,rfl,h,g,hg,hu⟩
  · rintro ⟨w,z,hx,hy,h,f,hf,hw⟩
    rwa [agree_bad hs hsym hx hy hg hf hu hw]

end Transversal

/-- The existence part of Drabik et al., Lemma 5.2. The input S only
needs to meet each P-block. The statement spells out the flip and
neighbor predicates for direct use in merge-sequence arguments. -/
theorem exists_firm_flip [Fintype V] [DecidableEq V]
    (row : V → V → Prop) (P : V → C) (S : Finset V)
    (hs : ∀ u, ∃ s ∈ S, P s = P u) (hsym : ∀ ⦃u v⦄, row u v → row v u) :
    ∃ f : V → V → Prop, (∀ u v, f u v = f v u) ∧
      (∀ u v u' v', refined row P S u = refined row P S u' →
        refined row P S v = refined row P S v' → f u v = f u' v') ∧
      ∀ u v, u ≠ v → row u v ≠ f u v → ∀ g : V → V → Prop,
        (∀ x y, g x y = g y x) →
        (∀ x y x' y', P x = P x' → P y = P y' → g x y = g x' y') →
        v ∈ closedReach (fun x => univ.filter (fun y => x ≠ y ∧ row x y ≠ g x y)) u 6 := by
  obtain ⟨f,hf,hclose⟩ := Transversal.exists_short_flip row P S hs hsym
  refine ⟨f,hf.1,hf.2,?_⟩
  intro u v _ hd g h₁ h₂
  have hmono : Monotone (closedReach (flipNeighbors row g) u) :=
    monotone_nat_of_le_succ (closedReach_step _ _)
  exact hmono (by decide : 3 ≤ 6) (hclose u v hd g ⟨h₁,h₂⟩)

end KiwiLean.R399
