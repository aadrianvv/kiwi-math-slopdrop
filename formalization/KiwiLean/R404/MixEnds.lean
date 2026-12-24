import KiwiLean.R404.MixOrder
import KiwiLean.R404.MomentAnnularLimit
import KiwiLean.R404.FiveAngular

/-! # Landing patches for two families of alternating arms

Every numbering starts with an open arm. The angular lift may go
past the seam of the square once. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open Five

variable {R T m h : ℕ} {u : Fin 4 → Site}

structure Patches (R m h : ℕ) (u : Fin 4 → Site) where
  key : Fin 4 → ℤ
  bounds : ∀ i, 0 ≤ key i ∧ key i ≤ 16*(R:ℤ)
  gap : ∀ i j, i < j → key i + 2*(m:ℤ) ≤ key j ∧ key j + 2*(m:ℤ) ≤ key i + 8*(R:ℤ)
  near : ∀ i, latticeDist (u i) (cyclic R (key i)) ≤ h

def dye (i : Fin 4) := parityColor true i

structure Base (R m h : ℕ) (u : Fin 4 → Site) (ω : Config) where
  P : Patches R m h u
  A : Threads ω {z | latticeDist 0 z = R}
  σ : Equiv.Perm (Fin 4)
  matching : ∀ i, parityColor A.first (σ i) = dye i
  inside : ∀ i, A.region (σ i) ⊆ boxAround 0 R
  apart : ∀ i j, i ≠ j → ∀ x ∈ A.region (σ i), R ≤ latticeDist 0 x + m →
      ∀ y ∈ A.region (σ j), 2*m < latticeDist x y
  land : ∀ i, Walk (A.region (σ i)) (neighbor (A.direction (σ i))) (cyclic R (P.key i))

structure Crown (R T m h : ℕ) (u : Fin 4 → Site) (ω : Config) where
  P : Patches R m h u
  trace : Fin 4 → Set Site
  radial : ∀ i, trace i ⊆ boxAround 0 T ∩ (boxAround 0 (R-1))ᶜ
  colored : ∀ i, ∀ z ∈ trace i, ω z = dye i
  disjoint : Pairwise fun i j => Disjoint (trace i) (trace j)
  apart : ∀ i j, i ≠ j → ∀ x ∈ trace i, latticeDist 0 x ≤ R + m →
      ∀ y ∈ trace j, 2*m < latticeDist x y
  land : ∀ i, ∃ z, latticeDist 0 z = T ∧ Walk (trace i) z (cyclic R (P.key i))

def base (R m h : ℕ) (u : Fin 4 → Site) := {ω | Nonempty (Base R m h u ω)}
def crown (R T m h : ℕ) (u : Fin 4 → Site) := {ω | Nonempty (Crown R T m h u ω)}

private def step : Equiv.Perm (Fin 4) :=
  ⟨![1,2,3,0],![3,0,1,2],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

private def turn (b : Bool) : Equiv.Perm (Fin 4) := if b then Equiv.refl _ else step

private theorem turn_color (b : Bool) (i : Fin 4) : parityColor b (turn b i) = dye i := by
  cases b <;> fin_cases i <;> rfl

theorem patches {x : Fin 4 → Site} {D : ℕ} (rp : 2 ≤ R) (rad : ∀ i, latticeDist 0 (x i) = R)
    (ord : StrictMono (fun i => rimKey R (x i)))
    (sep : ∀ i j, i ≠ j → 2*m < latticeDist (x i) (x j))
    (size : 2*R ≤ 160*D*h) (hp : 0 < h) (dp : 1 ≤ D) (b : Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (g : Fin 4 → ↥(cutGrid R h D)),
      ∃ P : Patches R m h (fun i => (g i).val), ∀ i,
        cyclic R (P.key i) = x (σ i) ∧ parityColor b (σ i) = dye i := by
  let k i := rimKey R (x (turn b i))
  let a i := if turn b i < turn b 0 then k i + 8*(R:ℤ) else k i
  have bound i := rim_bounds rp (rad (turn b i))
  change ∀ i, 0 ≤ k i ∧ k i < 8*(R:ℤ) at bound
  have eq (i) : cyclic R (a i) = x (turn b i) := by
    have := bound i
    unfold a cyclic
    split_ifs <;> first | omega | exact rimAt_key (rad _) | rw [add_sub_cancel_right];exact rimAt_key (rad _)
  choose g grid near using fun i => cutGrid_cover size hp dp (x:=x (turn b i))
    (by rw [rad];omega) (by rw [rad];omega)
  refine ⟨turn b,fun i => ⟨g i,grid i⟩,⟨a,?_,?_,?_⟩,fun i => ⟨eq i,turn_color b i⟩⟩
  · intro i
    have := bound i
    unfold a
    split <;> omega
  · intro i j ij
    have sorting : ((turn b i < turn b 0 ↔ turn b j < turn b 0) ∧ turn b i < turn b j) ∨
        (¬turn b i < turn b 0 ∧ turn b j < turn b 0 ∧ turn b j < turn b i) := by
      have aux : ∀ c : Bool, ∀ x y : Fin 4, x < y →
          (((turn c x < turn c 0 ↔ turn c y < turn c 0) ∧ turn c x < turn c y) ∨
          (¬turn c x < turn c 0 ∧ turn c y < turn c 0 ∧ turn c y < turn c x)) := by decide
      exact aux b i j ij
    rcases sorting with ⟨same,lt⟩|⟨left,right,lt⟩
    · have h := rimKey_gap (rad _) (rad _) (sep _ _ lt.ne) (ord lt).le
      change k i + 2*(m:ℤ) ≤ k j ∧ k j + 2*(m:ℤ) ≤ k i + 8*(R:ℤ) at h
      unfold a
      rw [if_congr same rfl rfl]
      split <;> omega
    have h := rimKey_gap (rad _) (rad _) (sep _ _ lt.ne) (ord lt).le
    change k j + 2*(m:ℤ) ≤ k i ∧ k i + 2*(m:ℤ) ≤ k j + 8*(R:ℤ) at h
    unfold a
    rw [ite_eq_right left,ite_eq_left right]
    omega
  intro i
  rw [eq]
  exact near i

#print axioms patches
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
