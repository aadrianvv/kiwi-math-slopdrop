import KiwiLean.R418.PersistentProfile
import KiwiLean.R418.BankFrame

/-! From the explicit singleton conclusion of the BL cut theorem to
§4's local tuple and set frames. No finite global shuffle code, padding
count, order on markers, or per-gap orbit injection is supplied as a
hypothesis. This does not formalize BL or BBH. -/
namespace KiwiLean.R418

open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- All representatives use the same permanent pad width and independently
choosable words, even if the left/right cuts and the distinguishing arities
of their individual entries are completely different. -/
theorem construct_patch_transports [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (I : ι ↪ α) (D U : Finset α) (disDU : Disjoint D U)
    (E : Finset ι) (indD : OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ D)
    (ind0 : OrbitIndiscernibleOn G I Set.univ ∅)
    (ntot : ∃ (n : ℕ) (w : Fin n ↪o ι), (∀ j, w j ∈ (Set.univ : Set ι)) ∧
      ∃ σ : Equiv.Perm (Fin n), ¬MatchOrbit G ∅ (I ∘ w) ((I ∘ w) ∘ σ))
    (persist : ∀ x ∈ U, x ∈ PersistentPatch G (I : ι → α))
    (profile : ∀ x : U, SplitProfile G (I : ι → α) x.val) :
    ∃ b : ℕ, ∀ k : ℕ, 0 < k → ∃ F : LocalTransports G α b k, F.D = D ∧
      (∀ x ∈ U, ∀ j, x ≠ F.pads j) ∧ (∀ x ∈ U, ∀ i j, x ≠ F.source i j) ∧
      ∀ x ∈ U, ∀ i j, CutChange G F.test (F.source i) j x ↔ j = i := by
  classical
  obtain ⟨m,u,order⟩ := robust_order_witness I Set.univ ∅ ind0 ntot
  let L (x : U) := (profile x).L
  let R (x : U) := (profile x).R
  have sides (x : U) := (profile x).sides (persist x x.property)
  have tests (x : U) : ∃ (n : ℕ) (r : Fin n), ∀ p q : Fin n ↪o ι, (∀ j, p j ∈ L x ∪ R x) →
      (∀ j, q j ∈ L x ∪ R x) → leftCount (L x) p = r.val → leftCount (L x) q = r.val+1 →
      ¬MatchOrbit G {x.val} (I ∘ p) (I ∘ q) := by
    obtain ⟨l,hl⟩ := (sides x).1
    obtain ⟨r,hr⟩ := (sides x).2.1
    have hL : ((L x ∪ R x) ∩ L x).Infinite := (Set.Iio_infinite l).mono (by
      intro a ha; have H := (profile x).lower (le_of_lt ha) hl; exact ⟨Or.inl H,H⟩)
    have hR : ((L x ∪ R x) \ L x).Infinite := (Set.Ioi_infinite r).mono (by
      intro a ha; have H := (profile x).upper (le_of_lt ha) hr
      exact ⟨Or.inr H,fun HH => (Set.disjoint_left.mp (profile x).separated) HH H⟩)
    exact adjacent_cut_witness I x.val (L x ∪ R x) (L x) hL hR (profile x).same (sides x).2.2
  choose width rank split using tests
  let h := max m (univ.sup width)
  have hwide (x : U) : width x ≤ h := (le_sup (mem_univ x)).trans (le_max_right ..)
  let bad := D ∪ U
  let A := (bad.finite_toSet.preimage_embedding I).toFinset
  let avoid := E ∪ A
  have off (z : ι) (hz : z ∉ avoid) : z ∉ E ∧ I z ∉ D ∧ I z ∉ U := by
    have hb : I z ∉ bad := fun hmem => hz (mem_union_right _ ((bad.finite_toSet.preimage_embedding I).mem_toFinset.mpr hmem))
    exact ⟨fun H => hz (mem_union_left _ H),fun H => hb (mem_union_left _ H),fun H => hb (mem_union_right _ H)⟩
  refine ⟨D.card+(h+h),?_⟩
  intro k hk
  obtain ⟨a,b,ha,hb,sep⟩ := common_extreme_banks L R (fun x => (profile x).lower) (fun x => (profile x).upper)
    (fun x => (sides x).1) (fun x => (sides x).2.1) avoid (bankSize h k)
  apply realized_bank_frame I D U (↑E : Set ι)ᶜ Set.univ indD hk u order (u.isLt.le.trans (le_max_left ..)) ((Nat.sub_le ..).trans (le_max_left ..)) a b sep
    (fun j => (off _ (ha j).1).1) (fun j => (off _ (hb j).1).1) (fun _ => trivial) (fun _ => trivial)
    (fun j => (off _ (ha j).1).2) (fun j => (off _ (hb j).1).2) disDU
  · intro x hx i j
    let z : U := ⟨x,hx⟩
    apply bank_unique_cut I x (L z ∪ R z) (L z) (profile z).same (rank z) (split z)
      ((rank z).isLt.le.trans (hwide z)) ((Nat.sub_le ..).trans (hwide z)) a b sep _ _ i j
    · intro v; exact ⟨Or.inl ((ha v).2 z),(ha v).2 z⟩
    · intro v; exact ⟨Or.inr ((hb v).2 z),fun H => (Set.disjoint_left.mp (profile z).separated) H ((hb v).2 z)⟩

#print axioms construct_patch_transports
end KiwiLean.R418
