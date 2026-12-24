import KiwiLean.R404.GateSimpleArms
import KiwiLean.R404.Dec23GPSArmSeparation
import KiwiLean.R404.TriangularContourBoxes

/-! The two same-colour arms also stay apart. Otherwise one could
recolour a short box between them without touching either of the
other two arms. The resulting monochromatic path in the punctured
square contradicts the lattice winding separation theorem. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Clock
open scoped Classical

def spaced (R m : ℕ) : Set Config :=
  {ω | ∃ A : Threads ω {z | latticeDist 0 z = R},
    (∀ i, A.region i ⊆ boxAround 0 R) ∧
    ∀ i j, i ≠ j → ∀ x ∈ A.region i, R ≤ latticeDist 0 x + m →
      ∀ y ∈ A.region j, 2*m < latticeDist x y}

private theorem walk_intersection {x y z u : Site} {R r : ℕ}
    (hx : x ∈ boxAround z R ∩ boxAround u r)
    (hy : y ∈ boxAround z R ∩ boxAround u r) :
    Walk (boxAround z R ∩ boxAround u r) x y := by
  simp only [boxAround_eq_prod,prod_inter_prod,Icc_inter_Icc] at hx hy ⊢
  exact (walk_integer_row hx.2 hx.1 hy.1).trans (walk_integer_column hy.1 hx.2 hy.2)

theorem separated_spaced {R m : ℕ} (size : 3*m < R) : separated R m ⊆ spaced R m := by
  rintro ω ⟨A,inside,apart⟩
  let U := fun i => A.region i ∩ {z | Walk (A.region i) (neighbor (A.direction i)) z}
  let T : Threads ω {z | latticeDist 0 z = R} :=
    { A with
      region := U
      disjoint := fun {_ _} ne => (A.disjoint ne).mono inter_subset_left inter_subset_left
      colored := fun i z hz => A.colored i z hz.1
      reaches := fun i => by
        obtain ⟨u,hu,path⟩ := A.reaches i
        exact ⟨u,hu,path.restrict_of_component fun _ w => w⟩ }
  refine ⟨T,fun i => inter_subset_left.trans (inside i),?_⟩
  change ∀ i j, i ≠ j → ∀ x ∈ U i, R ≤ latticeDist 0 x + m → ∀ y ∈ U j, 2*m < latticeDist x y
  intro i j ij x hx edge y hy
  by_cases same : parityColor A.first i = parityColor A.first j
  case neg => exact apart i j same x hx.1 edge y hy.1
  by_contra! close
  let V := boxAround x (2*m)
  let ν : Config := fun q => if q ∈ V then parityColor A.first i else ω q
  have preserve (k : Fin 4) (q : Site) (hq : q ∈ A.region k) : ν q = parityColor A.first k := by
    unfold ν
    split
    · rename_i h
      by_contra miss
      exact (apart i k miss x hx.1 edge q hq).not_ge h
    exact (A.colored k q hq).2
  let B : Threads ν {z | latticeDist 0 z = R} :=
    { A with colored := fun k q hq => ⟨(A.colored k q hq).1,preserve k q hq⟩ }
  let S := {q | q ∈ boxAround 0 R ∧ q ≠ 0 ∧ ν q = parityColor A.first i}
  have allowed (k : Fin 4) (eq : parityColor A.first k = parityColor A.first i) : A.region k ⊆ S :=
    fun q hq => ⟨inside k hq,(A.colored k q hq).1,(preserve k q hq).trans eq⟩
  have bridge : Walk S x y := by
    have self : x ∈ V := by simp [V,boxAround,latticeDist_self]
    apply (walk_intersection (u:=x) (r:=2*m)
      ⟨inside i hx.1,self⟩ ⟨inside j hy.1,close⟩).mono
    intro q hq
    refine ⟨hq.1,?_,ite_eq_left hq.2⟩
    rintro rfl
    have h : latticeDist x 0 ≤ 2*m := hq.2
    rw [latticeDist_comm] at h
    omega
  have first : Walk (A.region i) (neighbor (A.direction i)) x := hx.2
  have second : Walk (A.region j) (neighbor (A.direction j)) y := hy.2
  exact GPSLocal.opposite_clusters B ij same
    (((first.mono (allowed i rfl)).trans bridge).trans (second.mono (allowed j same.symm)).symm)

theorem critical_spaced {D : ℝ → Set Site} {B d : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ C : ℕ, 32 ≤ C ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ R : ℕ in atTop,
      a ≤ (siteLaw critical).real (spaced R (R/C)) * (R:ℝ)^(5/4:ℝ) := by
  obtain ⟨C,Cp,a,ap,law⟩ := critical_separated disks papers dp sharp
  refine ⟨max C 32,le_max_right _ _,a,ap,?_⟩
  filter_upwards [law,eventually_gt_atTop 0] with R low rp
  have mz : R/max C 32 ≤ R/C := Nat.div_le_div_left (le_max_left C 32) Cp
  have small : 3*(R/max C 32) < R := by
    have := (Nat.mul_le_mul_right (R/max C 32) (le_max_right C 32)).trans
      (Nat.mul_div_le R (max C 32))
    omega
  apply low.trans
  refine mul_le_mul_of_nonneg_right (measureReal_mono ?_) (by positivity)
  apply Subset.trans _ (separated_spaced small)
  rintro ω ⟨A,inside,away⟩
  refine ⟨A,inside,?_⟩
  intro i j ne x hx edge y hy
  exact lt_of_le_of_lt (by omega : 2*(R/max C 32) ≤ 2*(R/C)) (away i j ne x hx (by omega) y hy)

#print axioms separated_spaced
#print axioms critical_spaced
end KiwiLean.R404.Triangular.Nolin.Gates
