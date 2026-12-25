import KiwiLean.R404.RingBankEndpointTrim
/-! # A common physical separation for two opposite angular banks -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular

theorem chord_gap {g x y : ℝ} (gp : 0<g) (lo : g≤|x-y|) (hi : |x-y|≤2*π-g) :
    g/8 ≤ dist (direction x) (direction y) := by
  by_contra! h
  have cmp := no_wrap gp hi (by linarith only [h])
  linarith only [lo,cmp,gp]

theorem opposite_chords {g a b c x y : ℝ} (gp : 0<g) (mid : g≤b-a) (last : g≤2*π-c)
    (hx : x∈Icc 0 a) (hy : y∈Icc b c) : g/8 ≤ dist (direction x) (direction y) := by
  apply chord_gap gp
  · rw [abs_of_nonpos (by linarith only [hx.2,hy.1,mid,gp] : x-y≤0)]
    linarith only [hx.2,hy.1,mid]
  rw [abs_of_nonpos (by linarith only [hx.2,hy.1,mid,gp] : x-y≤0)]
  linarith only [hx.1,hy.2,last]

theorem bank_tip_clear {V : Set Site} (D : Pointed V) {g a b c e : ℝ} (mesh : D.Mesh e)
    (gp : 0<g) (ap : 0≤a) (bc : b≤c) (ab : g≤b-a) (last : g≤2*π-c) :
    (∀ x∈D.openArcBank 0 a, g/8-e ≤ D.tipDist b x ∧ g/8-e ≤ D.tipDist c x) ∧
    (∀ y∈D.openArcBank b c, g/8-e ≤ D.tipDist 0 y ∧ g/8-e ≤ D.tipDist a y) := by
  constructor
  · intro x hx
    have result (t : ℝ) (ht : t∈Icc b c) := D.opposite_bank_far mesh
      (fun q hq => opposite_chords gp ab last ⟨hq.1.le,hq.2.le⟩ ht) hx
    exact ⟨result b ⟨le_rfl,bc⟩,result c ⟨bc,le_rfl⟩⟩
  intro y hy
  have result (t : ℝ) (ht : t∈Icc 0 a) := D.opposite_bank_far mesh (fun q hq => by
    rw [dist_comm]; exact opposite_chords gp ab last ht ⟨hq.1.le,hq.2.le⟩) hy
  exact ⟨result 0 ⟨le_rfl,ap⟩,result a ⟨ap,le_rfl⟩⟩
#print axioms bank_tip_clear
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
