module
public import KiwiLean.Wave2_6Contacts
public import KiwiLean.Wave2_6MinimalFamily
public import KiwiLean.Wave2_6Separate

/-! Direct reduction of the finite convex-family upper bound to a
finite lattice midpoint inequality. -/
public section
namespace KiwiLean.Wave2_6
open Finset

/-- Tightened contact points are strictly exposed in addition to satisfying
the integral midpoint condition. The stronger reduction lets low-dimensional
arguments use this geometry, without changing the general midpoint-only API. -/
theorem hellyBound_of_exposed_midpointBound {d k t : ℕ}
    (hbound : ∀ V X : Finset (LatticePoint d), X.card = k → Disjoint V X →
      MidpointClosed V X →
      (∀ v ∈ V, ∃ f : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ w ∈ V, w ≠ v →
        f (latticeEmbed w) < f (latticeEmbed v)) → V.card ≤ t) :
    IsHellyBound (@standardLattice d) k t := by
  classical
  intro ι inst A hA hfull
  obtain ⟨X,S,w,hk,heq,_,hpriv⟩ := exists_minimal_lattice_family standardLattice A hfull
  let F := X ∪ univ.image w
  obtain ⟨B,hFB,hbox⟩ := exists_lattice_midpoint_box F
  have hXB : X ⊆ B := fun _ h => hFB (mem_union_left _ h)
  have hwB (i : S) : w i ∈ B := hFB (mem_union_right _ (mem_image_of_mem w (mem_univ i)))
  have hXA (z) : z ∈ X ↔ ∀ i ∈ S, standardLattice z ∈ A i := by
    change z ∈ (X : Set _) ↔ _
    rw [← heq]; rfl
  obtain ⟨owner,L,cut,hcut,hallow⟩ := finite_halfspace_separation B X S A
    (fun i _ => hA i) (fun z _ => hXA z)
  let score := fun (i : ↥(B \ X)) (z : LatticePoint d) => L i (standardLattice z)
  have hc (z) (hz : z ∈ B \ X) : ∃ i ∈ (univ : Finset ↥(B \ X)), cut i ≤ score i z :=
    ⟨⟨z,hz⟩,mem_univ _,hcut ⟨z,hz⟩⟩
  obtain ⟨W,hW,hstrict,hcover⟩ := tighten_finite_cuts score cut univ (B \ X) hc
  let V := W.image Prod.snd
  have hdis : Disjoint V X := by
    apply disjoint_left.mpr
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (mem_sdiff.mp (hW p hp).2.1).2
  have hm : MidpointClosed V X := by
    apply contact_midpointClosed B X L W (fun a ha b hb _ => hbox a ha b hb) hXB
      (fun p hp => (mem_sdiff.mp (hW p hp).2.1).1) hstrict
    · intro p hp x hx
      exact (hallow p.1 x (hXB hx) ((hXA x).1 hx _ (owner p.1).property)).trans_le (hW p hp).2.2
    · intro z hz hn
      exact hcover _ (mem_sdiff.mpr ⟨hz,hn⟩)
  have howner : S ⊆ W.image (fun p => (owner p.1).val) := by
    intro i hi
    let v : S := ⟨i,hi⟩
    have hbad : w v ∈ B \ X := mem_sdiff.mpr ⟨hwB v, fun hx =>
      (hpriv v).1 ((hXA _).1 hx i hi)⟩
    obtain ⟨p,hp,ht⟩ := hcover _ hbad
    refine mem_image.mpr ⟨p,hp,?_⟩
    by_contra hn
    have ha := (hpriv v).2 _ (owner p.1).property hn
    have hh := hallow p.1 (w v) (hwB v) ha
    exact (not_lt_of_ge ((hW p hp).2.2.trans ht)) hh
  have hV : V.card = W.card := contact_card W score hstrict
  refine ⟨S,(card_le_card howner).trans (card_image_le.trans ?_),?_⟩
  · rw [← hV]
    apply hbound V X hk hdis hm
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    refine ⟨L p.1,?_⟩
    intro w hw hwp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    exact hstrict p hp q hq (fun e => hwp (congrArg Prod.snd e.symm))
  · rw [heq, Set.encard_coe_eq_coe_finsetCard,hk]

/-- A bound on midpoint-closed configurations implies the stated
quantitative Helly bound. -/
theorem hellyBound_of_midpointBound {d k t : ℕ}
    (hbound : ∀ V X : Finset (LatticePoint d), X.card = k → Disjoint V X →
      MidpointClosed V X → V.card ≤ t) : IsHellyBound (@standardLattice d) k t :=
  hellyBound_of_exposed_midpointBound (fun V X hk hd hm _ => hbound V X hk hd hm)

#print axioms hellyBound_of_midpointBound
end KiwiLean.Wave2_6
