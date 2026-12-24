import KiwiLean.R404.TriangularReservoirAtoms

/-! R404: the geometric part of FISHER (6), the upper cutoff for
central resampling. A lost wired site must have an arm in genuinely
unforced interior bits. A long wired boundary by itself does not
supply this arm. The one-arm estimate is not asserted here. -/

noncomputable section

open Set Relation
open scoped Classical ENNReal BigOperators

namespace KiwiLean.R404.Triangular

theorem siteRadius_add_le (x y : Site) : siteRadius (x+y) ≤ siteRadius x + siteRadius y := by
  apply max_le
  · exact (Int.natAbs_add_le x.1 y.1).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (Int.natAbs_add_le x.2 y.2).trans
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Sup-norm distance in triangular lattice coordinates. -/
def latticeDist (x y : Site) : ℕ := siteRadius (y-x)

theorem latticeDist_comm (x y : Site) : latticeDist x y = latticeDist y x := by
  have he : y-x = -(x-y) := by abel
  change siteRadius (y-x) = siteRadius (x-y)
  calc
    _ = siteRadius (-(x-y)) := congrArg siteRadius he
    _ = _ := by
      change max (-(x.1-y.1)).natAbs (-(x.2-y.2)).natAbs =
        max (x.1-y.1).natAbs (x.2-y.2).natAbs
      simp only [Int.natAbs_neg]

theorem latticeDist_triangle (x y z : Site) :
    latticeDist x z ≤ latticeDist x y + latticeDist y z := by
  unfold latticeDist
  have he : z-x = (y-x)+(z-y) := by abel
  rw [show siteRadius (z-x) = siteRadius ((y-x)+(z-y)) from congrArg siteRadius he]
  exact siteRadius_add_le _ _

theorem adjacent_latticeDist_le_one {x y : Site} (h : adjacent x y) : latticeDist x y ≤ 1 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (|c - a| = 1 ∧ d = b) ∨ (c = a ∧ |d - b| = 1) ∨
    (c + d = a + b ∧ |c - a| = 1) at h
  change max (c-a).natAbs (d-b).natAbs ≤ 1
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · obtain ⟨ha,hb⟩ := abs_le.mp h₁.le
    omega
  · obtain ⟨ha,hb⟩ := abs_le.mp h₂.le
    omega
  · obtain ⟨ha,hb⟩ := abs_le.mp h₂.le
    omega

namespace Walk

/-- A walk either stays in the indicated region or exhibits a first
exit edge together with a prefix entirely in the region. -/
theorem stay_or_first_exit {U D : Set Site} {x y : Site} (h : Walk U x y) (hx : x ∈ D) :
    Walk (U ∩ D) x y ∨
      ∃ u v, Walk (U ∩ D) x u ∧ adjacent u v ∧ v ∈ U ∧ v ∉ D := by
  obtain ⟨hxU,hw⟩ := h
  induction hw with
  | refl => exact Or.inl (Walk.refl ⟨hxU,hx⟩)
  | @tail y z _ he ih =>
    rcases ih with hstay | hexit
    · by_cases hz : z ∈ D
      · exact Or.inl (hstay.tail he.1 ⟨he.2,hz⟩)
      · exact Or.inr ⟨y,z,hstay,he.1,he.2,hz⟩
    · exact Or.inr hexit

/-- A walk that cannot be kept outside a core visits some vertex of
the core along an initial walk. The start itself may be in the core. -/
theorem avoids_or_visits {U D : Set Site} {x y : Site} (h : Walk U x y) :
    Walk (U ∩ Dᶜ) x y ∨ ∃ u ∈ D, Walk U x u := by
  by_cases hx : x ∈ D
  · exact Or.inr ⟨x,hx,Walk.refl h.1⟩
  · rcases h.stay_or_first_exit (D := Dᶜ) hx with hstay | ⟨a,b,ha,hab,hb,hb'⟩
    · exact Or.inl hstay
    · exact Or.inr ⟨b,by simpa using hb', (ha.mono inter_subset_left).tail hab hb⟩

end Walk

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

def openInterior (i : ι) (bits : G.interior i → Bool) : Set Site :=
  {x | ∃ hx : x ∈ G.interior i, bits ⟨x,hx⟩ = true}

theorem wiredSites_inter_interior (i : ι) (bits : G.interior i → Bool) :
    G.wiredSites i bits ∩ G.interior i = G.openInterior i bits := by
  ext x
  constructor
  · rintro ⟨hx,hi⟩
    rcases hx with hb | hb
    · exact (Set.disjoint_left.mp (G.boundary_visible i i) hb hi).elim
    · exact hb
  · rintro ⟨hi,hb⟩
    exact ⟨Or.inr ⟨hi,hb⟩,hi⟩

/-- An unforced interior arm witnessed by genuinely open strict-interior
vertices. The path never uses a forced-open boundary vertex. -/
def InteriorArm (i : ι) (bits : G.interior i → Bool) (x : Site) (L : ℕ) : Prop :=
  ∃ y, L ≤ latticeDist x y ∧ Walk (G.openInterior i bits) x y

theorem openInterior_subset_wiredSites (i : ι) (bits : G.interior i → Bool) :
    G.openInterior i bits ⊆ G.wiredSites i bits := fun _ h => Or.inr h

/-- FISHER §3 (6)'s deterministic forcing event. If outside-core bits
are unchanged, losing wired membership entails a plain interior arm.
The quantitative separation premise is satisfied, for example, by
a core of radius t/4, boundary outside t/2 and arm length t/10
once rounding is accounted for. -/
theorem lost_site_has_interior_arm {i : ι} {old new : G.interior i → Bool}
    {D : Set Site} {center x : Site} {inner outer L : ℕ}
    (hag : ∀ a : G.interior i, a.val ∉ D → old a = new a)
    (hcore : ∀ a ∈ D, latticeDist center a ≤ inner)
    (hboundary : ∀ b ∈ G.boundary i, outer ≤ latticeDist center b)
    (hsep : inner + 2*L ≤ outer)
    (hx : x ∈ G.wiredCluster i old) (hlost : x ∉ G.wiredCluster i new) :
    G.InteriorArm i old x L := by
  obtain ⟨hxi,c,hc,hwalk⟩ := hx
  have hci : c ∉ G.interior i := Set.disjoint_left.mp (G.boundary_visible i i) hc
  rcases hwalk.symm.stay_or_first_exit hxi with hstay | ⟨u,v,hu,huv,_,hvi⟩
  · exact (hci hstay.target_mem.2).elim
  have hb : v ∈ G.boundary i := G.separates i hu.target_mem.2 huv hvi
  rw [G.wiredSites_inter_interior] at hu
  rcases hu.avoids_or_visits (D := D) with hkeep | ⟨a,ha,hw⟩
  · have hnew : Walk (G.wiredSites i new) x u := hkeep.mono (by
      intro y hy
      obtain ⟨⟨hyi,hyopen⟩,hyD⟩ := hy
      exact Or.inr ⟨hyi,(hag ⟨y,hyi⟩ hyD).symm.trans hyopen⟩)
    exact (hlost ⟨hxi,v,hb,(hnew.tail huv (Or.inl hb)).symm⟩).elim
  · by_cases hax : L ≤ latticeDist x a
    · exact ⟨a,hax,hw⟩
    · by_cases hux : L ≤ latticeDist x u
      · exact ⟨u,hux,hu⟩
      · have hv := hboundary v hb
        have hca := hcore a ha
        have ht₁ := latticeDist_triangle center a x
        rw [latticeDist_comm a x] at ht₁
        have ht₂ := latticeDist_triangle center x u
        have ht₃ := latticeDist_triangle center u v
        have hstep := adjacent_latticeDist_le_one huv
        omega

/-- The entire positive volume loss is bounded by the count of sites
with the arm just proved. No monotonicity of the coupling is needed
for this upper (positive-part) estimate. -/
theorem wiredMass_tsub_le_armCount {i : ι} (hfin : (G.interior i).Finite)
    {old new : G.interior i → Bool} {D : Set Site} {center : Site} {inner outer L : ℕ}
    (hag : ∀ a : G.interior i, a.val ∉ D → old a = new a)
    (hcore : ∀ a ∈ D, latticeDist center a ≤ inner)
    (hboundary : ∀ b ∈ G.boundary i, outer ≤ latticeDist center b)
    (hsep : inner + 2*L ≤ outer) :
    G.wiredMass i old - G.wiredMass i new ≤
      ({x ∈ G.interior i | G.InteriorArm i old x L}).ncard := by
  have hW : (G.wiredCluster i new).Finite := hfin.subset fun _ h => h.1
  have hcard := Set.ncard_le_ncard_sdiff_add_ncard (G.wiredCluster i old) (G.wiredCluster i new) hW
  have hsub : G.wiredCluster i old \ G.wiredCluster i new ⊆
      {x ∈ G.interior i | G.InteriorArm i old x L} :=
    fun _ h => ⟨h.1.1,G.lost_site_has_interior_arm hag hcore hboundary hsep h.1 h.2⟩
  have ht := Set.ncard_le_ncard hsub (hfin.subset inter_subset_left)
  unfold wiredMass
  omega

#print axioms lost_site_has_interior_arm
#print axioms wiredMass_tsub_le_armCount

end ReservoirGeometry
end KiwiLean.R404.Triangular
