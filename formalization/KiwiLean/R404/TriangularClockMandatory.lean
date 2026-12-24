import KiwiLean.R404.TriangularClockInfluence

/-!
# Mandatory sites of two same-color disjoint arms

On the successful two-and-two event, a white site is indispensable
if and only if every possible disjoint pair of white arms uses it.
This is a property of the original configuration. Recoloring costs
exactly p; the negative Russo term can be read by reflection.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398 Pivotal MeasureTheory Set Function
open scoped Classical
noncomputable section

abbrev WhitePair (ω : Config) (k : ℕ) :=
  ColorArmBundle (Fin 2) (fun _ => openSites ω) 0 1 k

def mandatory (x : Site) (k : ℕ) : Set Config :=
  {ω | FourBox ω 0 k ∧ ∀ B : WhitePair ω k, ∃ i, x ∈ B.region i}

variable {k : ℕ} {x : Site} {ω : Config}

abbrev FourWitness (ω : Config) (k : ℕ) :=
  ColorArmBundle (Fin 2 ⊕ Fin 2) (pivotalColors ω) 0 1 k

def whitePart (W : FourWitness ω k) : WhitePair ω k :=
  ⟨fun i => W.region (.inl i),fun i => W.source (.inl i),fun i => W.target (.inl i),
   fun _ _ h => W.disjoint (fun e => h (Sum.inl.inj e)),
   fun i => W.colored (.inl i),fun i => W.starts (.inl i),
   fun i => W.ends (.inl i),fun i => W.walk (.inl i)⟩

private theorem close_iff_avoid (h : FourBox ω 0 k) :
    FourBox (update ω x false) 0 k ↔ ∃ B : WhitePair ω k, ∀ i, x ∉ B.region i := by
  constructor
  · rintro ⟨W⟩
    let B := whitePart W
    have avoids : ∀ i, x ∉ B.region i := by
      intro i hit
      have white : update ω x false x = true := (B.colored i hit).1
      simp at white
    refine ⟨{ B with colored := ?_ },avoids⟩
    intro i y hy
    have ne : y ≠ x := fun e => avoids i (e ▸ hy)
    obtain ⟨col,inside⟩ := B.colored i hy
    exact ⟨by simpa only [openSites,mem_ofPred_eq,update_of_ne ne] using col,inside⟩
  rintro ⟨B,avoids⟩
  obtain ⟨W⟩ := h
  have black (i : Fin 2) : W.region (.inr i) ⊆
      {q | update ω x false q = false} ∩ boxAround 0 k := by
    intro y hy
    obtain ⟨col,inside⟩ := W.colored (.inr i) hy
    refine ⟨?_,inside⟩
    change update ω x false y = false
    by_cases e : y = x
    · simp [e]
    rw [update_of_ne e]
    exact col
  have white : WhitePair (update ω x false) k := by
    refine { B with colored := ?_ }
    intro i y hy
    have ne : y ≠ x := fun e => avoids i (e ▸ hy)
    obtain ⟨col,inside⟩ := B.colored i hy
    exact ⟨by simpa only [openSites,mem_ofPred_eq,update_of_ne ne] using col,inside⟩
  apply join_closed white
  exact ⟨_,_,_,_,_,_,W.disjoint (show Sum.inr (0:Fin 2) ≠ Sum.inr (1:Fin 2) by simp),
    black 0,black 1,W.starts (.inr 0),W.starts (.inr 1),W.ends (.inr 0),
    W.ends (.inr 1),W.walk (.inr 0),W.walk (.inr 1)⟩

theorem mandatory_eq (x : Site) (k : ℕ) :
    mandatory x k = directed x k true ∩ {ω | ω x = true} := by
  ext ω
  constructor
  · rintro ⟨h,all⟩
    obtain ⟨W⟩ := h
    obtain ⟨i,hi⟩ := all (whitePart W)
    have col : ω x = true := ((whitePart W).colored i hi).1
    have up : update ω x true = ω := by rw [← col,update_eq_self]
    refine ⟨⟨by rw [up]; exact ⟨W⟩,?_⟩,col⟩
    intro hit
    obtain ⟨B,avoid⟩ := (close_iff_avoid ⟨W⟩).mp hit
    obtain ⟨j,hj⟩ := all B
    exact avoid j hj
  rintro ⟨⟨h,no⟩,col⟩
  have up : update ω x true = ω := by rw [← col,update_eq_self]
  rw [up] at h
  refine ⟨h,?_⟩
  intro B
  by_contra! misses
  exact no ((close_iff_avoid h).mpr ⟨B,misses⟩)

theorem reads_directed (x : Site) (k : ℕ) (b : Bool) :
    ReadsSites (boxAround 0 k ∩ {x}ᶜ) (directed x k b) := by
  intro ω ν h
  have hit (c : Bool) : FourBox (update ω x c) 0 k ↔ FourBox (update ν x c) 0 k := by
    apply reads_fourBox 0 k
    intro y hy
    by_cases e : y=x
    · subst y
      simp
    rw [update_of_ne e,update_of_ne e]
    exact h y ⟨hy,e⟩
  exact and_congr (hit b) (not_congr (hit (!b)))

theorem mandatory_factor (p : Icc (0:ℝ) 1) (x : Site) (k : ℕ) :
    (siteLaw p).real (mandatory x k) = (siteLaw p).real (directed x k true) * (p:ℝ) := by
  have off : Disjoint (boxAround 0 k ∩ {x}ᶜ) ({x} : Set Site) :=
    Set.disjoint_left.mpr fun _ h hx => h.2 hx
  have one : ReadsSites ({x} : Set Site) {ω | ω x=true} := by
    intro a b h
    change (a x=true) ↔ (b x=true)
    rw [h x (Set.mem_singleton x)]
  rw [mandatory_eq,measureReal_inter_of_reads p ((finite_boxAround 0 k).subset inter_subset_left)
    (finite_singleton _) off (reads_directed x k true) one,open_site_mass]

theorem directed_reflect (p : Icc (0:ℝ) 1) (x : Site) (k : ℕ) :
    (siteLaw (unitInterval.symm p)).real (directed x k true) =
      (siteLaw p).real (directed x k false) := by
  have ms := (reads_directed x k true).asColors.measurableSet
    ((finite_boxAround 0 k).subset inter_subset_left)
  rw [← (measurePreserving_flipColors p).map_eq,map_measureReal_apply measurable_flipColors ms]
  congr 1
  ext ω
  have hit (b : Bool) : FourBox (update (flipColors ω) x b) 0 k ↔
      FourBox (update ω x (!b)) 0 k := by
    have e : update (flipColors ω) x b = flipColors (update ω x (!b)) := by
      funext y
      by_cases h : y=x
      · simp [h,flipColors]
      simp only [flipColors,update_of_ne h]
    rw [e]
    have inv (w : Config) : flipColors (flipColors w) = w := by
      funext y
      simp [flipColors]
    exact ⟨four_flip,fun a => four_flip (by simpa only [inv] using a)⟩
  exact and_congr (hit true) (not_congr (hit false))

#print axioms mandatory_eq
#print axioms mandatory_factor
#print axioms directed_reflect

end
end KiwiLean.R404.Triangular.Clock
