module

public import KiwiLean.P26a.FaceIdeal
public import KiwiLean.P26a.GlueRigidity

public section

/-!
# Vertex links and rigid stars

Taking a link preserves the missing-face bound. The cone graph of a
vertex link maps into the original graph on exactly the corresponding
closed neighborhood, so the cone and gluing results apply.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Complex

open RigidityMatrix

variable {V : Type*} [DecidableEq V] (Δ : Complex V) (x : V)

abbrev Neighbors := {v : V // Δ.Edge x v}

@[expose] def link : Complex (Δ.Neighbors x) where
  face s := Δ.face (insert x (s.image Subtype.val))
  empty := by simpa using Δ.vertex x
  vertex i := by simpa using i.property.2
  down hsub h := Δ.down (Finset.insert_subset_insert x (Finset.image_mono _ hsub)) h

variable {Δ x}

theorem Small.link (h : Δ.Small) (x : V) : (Δ.link x).Small := by
  intro s hs
  obtain ⟨t, sub, bad⟩ := Δ.minimal (s := insert x (s.image Subtype.val)) hs.1
  have incl : s.image Subtype.val ⊆ t := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    by_contra hn
    apply bad.1
    have face := hs.2 (s.erase i) (Finset.erase_ssubset hi)
    refine Δ.down (t := insert x ((s.erase i).image Subtype.val)) ?_ face
    intro w hw
    rcases Finset.mem_insert.mp (sub hw) with rfl | hw'
    · exact Finset.mem_insert_self _ _
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw'
      have ne : j ≠ i := fun e => hn (e ▸ hw)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne, hj⟩))
  have card := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at card
  exact card.trans (h t bad)

variable (Δ x)

@[expose] def star : Option (Δ.Neighbors x) → V
  | none => x
  | some v => v.val

theorem star_injective : Function.Injective (Δ.star x) := by
  rintro (_|v) (_|w) h
  · rfl
  · exact (w.property.1 h).elim
  · exact (v.property.1 h.symm).elim
  · exact congrArg some (Subtype.ext h)

theorem star_edge (v w : Option (Δ.Neighbors x)) (h : cone (Δ.link x).Edge v w) :
    Δ.Edge (Δ.star x v) (Δ.star x w) := by
  cases v <;> cases w
  · exact False.elim h
  · rename_i w
    exact w.property
  · rename_i v
    exact ⟨v.property.1.symm, by rw [Finset.pair_comm]; exact v.property.2⟩
  · rename_i v w
    change (Δ.link x).Edge v w at h
    refine ⟨fun e => h.1 (Subtype.ext e), ?_⟩
    have a : Δ.face (insert x (({v,w} : Finset _).image Subtype.val)) := h.2
    rw [Finset.image_insert, Finset.image_singleton] at a
    exact Δ.down (Finset.subset_insert _ _) a

variable {Δ} [Fintype V] {m : ℕ}

/-- The inductive step needs connectivity of the original graph and
at least m+1 common star vertices on every edge. -/
theorem rigid_of_links (conn : Connected Δ.Edge) (overlap : Overlap Δ.Edge (m+1))
    (links : ∀ x, GenericallyRigid (Δ.link x).Edge m) :
    GenericallyRigid Δ.Edge (m+1) := by
  classical
  intro p hp
  apply rigid_of_exact
  intro u hu
  have motion := (mem_ker u).mp hu
  have reps (v : V) : ∃ c, ∀ w, Adjacent Δ.Edge v w → ∀ i, trivialMap p c (w, i) = u (w, i) := by
    have hq := hp.restrict (Δ.star v) (Δ.star_injective v) id Function.injective_id
    have rigid := (links v).cone_rigid _ hq
    let y : Option (Δ.Neighbors v) × Fin (m+1) → ℝ := fun e => u (Δ.star v e.1, e.2)
    have hmove : y ∈ (strain (cone (Δ.link v).Edge) (p ∘ Δ.star v)).ker := by
      apply (mem_ker y).mpr
      exact fun a b edge => motion _ _ (Δ.star_edge v a b edge)
    obtain ⟨c, hc⟩ := exact_of_rigid rigid hmove
    refine ⟨c, ?_⟩
    intro w hw i
    rcases hw with rfl | edge
    · exact congrFun hc (none, i)
    · exact congrFun hc (some ⟨w,edge⟩, i)
  obtain ⟨c, hc⟩ := hp.glue conn overlap (fun v i => u (v,i)) reps
  exact ⟨c, funext fun e => hc e.1 e.2⟩

#print axioms Small.link
#print axioms rigid_of_links

end KiwiLean.P26a.FaceRing.Complex
