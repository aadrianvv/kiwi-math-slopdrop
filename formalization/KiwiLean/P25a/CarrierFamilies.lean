import KiwiLean.P25a.RetainedRows
import KiwiLean.R418.ContactCriterion
import KiwiLean.R418.PatchCut

/-! R407 §4 on actual carrier sequences. Intersecting patches transfer
in one direction by the singleton criteria and local exterior palette.
Sweeping under a finite guard preserves finiteness of exterior types. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I J : ℚ ↪ α}

def Carrier (G : GroupOn α) (I : ℚ ↪ α) :=
  OrbitIndiscernibleOn G I Set.univ ∅ ∧ NotAnIndiscernibleSet G I

theorem Carrier.shift (h : Carrier G I) (g : G) : Carrier G (I.trans g.val.toEmbedding) := by
  refine ⟨shift_ind h.1 g,?_⟩
  have move {n : ℕ} (v : Fin n → α) : MatchOrbit G ∅ v (g.val ∘ v) :=
    ⟨g,g.property,by simp,fun _ => rfl⟩
  obtain ⟨n,w,σ,bad⟩ := h.2
  exact ⟨n,w,σ,fun good => bad ((move (I ∘ w)).trans
    (good.trans (move ((I ∘ w) ∘ σ)).symm))⟩

theorem Carrier.subrow (h : Carrier G I) (d : ℚ ↪o ℚ) :
    Carrier G (d.toEmbedding.trans I) := by
  refine ⟨fun n p q _ _ => h.1 n (p.trans d) (q.trans d)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _),?_⟩
  obtain ⟨n,p,σ,bad⟩ := h.2
  have mv := h.1 n p (p.trans d) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨n,p,σ,fun good => bad (mv.trans (good.trans (MatchOrbit.symm ?_)))⟩
  obtain ⟨g,hg,fg,e⟩ := mv
  exact ⟨g,hg,fg,fun i => e (σ i)⟩

theorem Carrier.own (h : Carrier G I) (t : ℚ) : I t ∈ PersistentPatch G I :=
  sequence_in_own_persistent_patch I h.1 h.2 t

theorem row_of_not_carrier (h : OrbitIndiscernibleOn G I Set.univ ∅)
    (no : ¬Carrier G I) : Row G (Set.range I) := by
  classical
  have sorted {n : ℕ} (p : Fin n ↪ ℚ) :
      ∃ (a : Fin n ↪o ℚ) (σ : Equiv.Perm (Fin n)), (p : Fin n → ℚ) = a ∘ σ := by
    let S := univ.map p
    have card : S.card = n := by simp [S]
    let e := S.orderIsoOfFin card
    let f (i : Fin n) : S := ⟨p i,mem_map_of_mem p (mem_univ i)⟩
    let b : Fin n ≃ S := Equiv.ofBijective f ⟨fun i j he => p.injective (congrArg Subtype.val he),by
      rintro ⟨v,hv⟩
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact ⟨i,rfl⟩⟩
    refine ⟨S.orderEmbOfFin card,b.trans e.symm.toEquiv,funext (fun i => ?_)⟩
    exact (congrArg Subtype.val (e.apply_symm_apply (b i))).symm
  have allp {n : ℕ} (p : Fin n ↪o ℚ) (σ : Equiv.Perm (Fin n)) :
      MatchOrbit G ∅ (I ∘ p) ((I ∘ p) ∘ σ) :=
    Classical.byContradiction (fun bad => no ⟨h,n,p,σ,bad⟩)
  refine ⟨Set.infinite_range_of_injective I.injective,set_indisc_range_of_words I ?_⟩
  intro n p q
  obtain ⟨a,σ,ha⟩ := sorted p
  obtain ⟨b,τ,hb⟩ := sorted q
  rw [ha,hb]
  exact (allp a σ).symm.trans ((h n a b (fun _ => Set.mem_univ _)
    (fun _ => Set.mem_univ _)).trans (allp b τ))

structure SequenceLaws (G : GroupOn α) : Prop where
  cut : ∀ {I : ℚ ↪ α}, Carrier G I → OneCutProfiles G I
  trivial : ∀ {I : ℚ ↪ α}, Carrier G I → EndlessTrivial G I
  exclusion : ∀ {I J : ℚ ↪ α}, Carrier G I → Carrier G J → NoDoubleBreak G I J

def UniformPatches (G : GroupOn α) :=
  ∀ n : ℕ, ∃ k, ∀ I : ℚ ↪ α, Carrier G I → PatchBound G (PersistentPatch G I) n k

theorem SequenceLaws.swept (h : SequenceLaws G) (bound : UniformPatches G)
    (seq : Carrier G I) {S : Finset α} {a : α} (ha : a ∈ PersistentPatch G I)
    (hs : a ∈ S) : ExteriorFinite G (sweep G S (PersistentPatch G I)) := by
  classical
  choose K palette using bound
  have remove (J : ℚ ↪ α) (hj : Carrier G J) : CofiniteIndiscernibleTriviality G J := by
    intro E D single
    have low (x : ℚ) : ∃ j ∈ (↑E : Set ℚ)ᶜ, j < x := by
      obtain ⟨j,hj,hE⟩ := ((Set.Iio_infinite x).sdiff E.finite_toSet).nonempty
      exact ⟨j,hE,hj⟩
    have high (x : ℚ) : ∃ j ∈ (↑E : Set ℚ)ᶜ, x < j := by
      obtain ⟨j,hj,hE⟩ := ((Set.Ioi_infinite x).sdiff E.finite_toSet).nonempty
      exact ⟨j,hE,hj⟩
    obtain ⟨j,jm,_⟩ := low 0
    exact h.trivial hj _ ⟨⟨j,jm⟩,fun x _ => ⟨low x,high x⟩⟩ D single
  apply sweep_finite (P := genuineSequencePatches G ℚ) ⟨I,seq,rfl⟩ ha hs
  · rintro g hg _ ⟨J,hJ,rfl⟩
    exact ⟨_,Carrier.shift hJ ⟨g,hg⟩,(persistent_image J g hg).symm⟩
  · rintro _ _ ⟨J,hJ,rfl⟩ ⟨L,hL,rfl⟩ meet
    rcases persistent_contact J L (h.cut hJ) (h.cut hL) (h.trivial hJ) (h.trivial hL)
      (h.exclusion hJ hL) meet with l|r
    · exact Or.inl (persistent_patch_transfers J _ (finite_exterior_deletion J (remove J hJ))
        K (fun n => palette n L hL) l)
    · exact Or.inr (persistent_patch_transfers L _ (finite_exterior_deletion L (remove L hL))
        K (fun n => palette n J hJ) r)
  · intro n
    refine ⟨K n,?_⟩
    rintro _ ⟨J,hJ,rfl⟩
    exact palette n J hJ

#print axioms SequenceLaws.swept
end KiwiLean.P25a
