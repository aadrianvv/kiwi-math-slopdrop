import KiwiLean.R405.CompactConeDistance
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! Infimum of actual admissible arc lengths: fixed physical chart and
singular endpoints can be handled in the arc constructors. The proof does
not assume a cone metric or an a priori finite-area result. -/
namespace KiwiLean.R405
open Set Function
variable {X:Type*} [MetricSpace X]
noncomputable section

/-- A numerical set of admissible lengths, realized by actual finite
chains of physical arcs. -/
structure ConeArcLengths (c:ℝ) where
  lengths : X→X→Set ℝ
  nonempty : ∀ a b,(lengths a b).Nonempty
  lower : ∀ a b,∀ l∈lengths a b,c*dist a b≤l
  reverse : ∀ a b,lengths a b=lengths b a
  concatenate : ∀ a b z,∀ l∈lengths a b,∀ m∈lengths b z,l+m∈lengths a z
  radial : ∀ a:X,∀ ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧
    ∀ b:X,dist a b<δ→∃l∈lengths a b,l<ε

def ConeArcLengths.distance {c:ℝ} (L:ConeArcLengths (X:=X) c) (a b:X) := sInf (L.lengths a b)

theorem ConeArcLengths.bdd {c:ℝ} (L:ConeArcLengths (X:=X) c) (a b:X) :
    BddBelow (L.lengths a b) := ⟨c*dist a b,L.lower a b⟩

theorem ConeArcLengths.distance_lower {c:ℝ} (L:ConeArcLengths (X:=X) c) (a b:X) :
    c*dist a b≤L.distance a b := le_csInf (L.nonempty a b) (L.lower a b)

theorem ConeArcLengths.distance_upper {c:ℝ} (L:ConeArcLengths (X:=X) c) {a b:X}
    {l:ℝ} (h:l∈L.lengths a b) : L.distance a b≤l := csInf_le (L.bdd a b) h

theorem ConeArcLengths.distance_symm {c:ℝ} (L:ConeArcLengths (X:=X) c) (a b:X) :
    L.distance a b=L.distance b a := by unfold distance;rw [L.reverse]

theorem ConeArcLengths.distance_triangle {c:ℝ} (L:ConeArcLengths (X:=X) c) (a b z:X) :
    L.distance a z≤L.distance a b+L.distance b z := by
  by_contra! h
  let ε := (L.distance a z-(L.distance a b+L.distance b z))/3
  have ep : 0<ε := by dsimp [ε];linarith
  obtain ⟨l,hl,ld⟩ := exists_lt_of_csInf_lt (L.nonempty a b)
    (show sInf (L.lengths a b)<L.distance a b+ε from lt_add_of_pos_right _ ep)
  obtain ⟨m,hm,md⟩ := exists_lt_of_csInf_lt (L.nonempty b z)
    (show sInf (L.lengths b z)<L.distance b z+ε from lt_add_of_pos_right _ ep)
  have H := L.distance_upper (L.concatenate a b z l hl m hm)
  dsimp [ε] at ld md
  linarith

/-- Pulling a physical curve through f preserves admissibility and never
increases its length. This suffices for global nonexpansion of the infimum. -/
theorem ConeArcLengths.distance_nonexpanding {c:ℝ} (L:ConeArcLengths (X:=X) c) (f:X→X)
    (maps : ∀ a b,∀ l∈L.lengths a b,∃m∈L.lengths (f a) (f b),m≤l) (a b:X) :
    L.distance (f a) (f b)≤L.distance a b := by
  apply le_csInf (L.nonempty a b)
  intro l hl
  obtain ⟨m,hm,ml⟩ := maps a b l hl
  exact (L.distance_upper hm).trans ml

theorem ConeArcLengths.injective_of_nonexpanding [CompactSpace X] {c:ℝ} (L:ConeArcLengths (X:=X) c)
    (cp:0<c) {f:X→X} (hs:Surjective f)
    (maps : ∀ a b,∀ l∈L.lengths a b,∃m∈L.lengths (f a) (f b),m≤l) :
    Injective f := by
  apply cone_nonexpanding_injective hs L.distance cp
    L.distance_symm L.distance_triangle L.distance_lower
  · intro a ε ep
    obtain ⟨δ,dp,H⟩ := L.radial a ε ep
    refine ⟨δ,dp,fun b hb=>?_⟩
    obtain ⟨l,hl,le⟩ := H b hb
    exact (L.distance_upper hl).trans_lt le
  · exact L.distance_nonexpanding f maps

#print axioms ConeArcLengths.distance_triangle
#print axioms ConeArcLengths.injective_of_nonexpanding
end
end KiwiLean.R405
