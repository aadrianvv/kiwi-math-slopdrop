import KiwiLean.R404.FiveTrials
import KiwiLean.R404.ExteriorHarris
import KiwiLean.R404.TwinCount

/-! Exterior landing event for five paths. The two paths on the
positive horizontal side retain disjoint regions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates
open scoped Classical

structure Outer (n : ℕ) (z : Site) (R m : ℕ) (ω : Config) where
  region : Fin 5 → Set Site
  wall : Fin 5 → Site
  hit : Fin 5 → Site
  side : ∀ i, face n (!(kind i)) (corner i) (wall i)
  edge : ∀ i, latticeDist z (hit i) = R
  board : ∀ i, region i ⊆ axisRectangle 0 0 n n
  colour : ∀ i, ∀ q ∈ region i, ω q = kind i
  outer : ∀ i, region i ⊆ insert (hit i) (boxAround z R)ᶜ
  road : ∀ i, Walk (region i) (wall i) (hit i)
  apart : ∀ i j, i ≠ j → ∀ q ∈ region i, latticeDist z q ≤ R+m →
    ∀ x ∈ region j, 2*m < latticeDist q x
  separate : Disjoint (region 1) (region 2)

def exterior5 (n : ℕ) (z : Site) (R m : ℕ) : Set Config :=
  {ω | Nonempty (Outer n z R m ω)}

def landing (n : ℕ) (z : Site) (R m h : ℕ) (u : Fin 5 → Site) : Set Config :=
  {ω | ∃ (A : Outer n z R m ω) (π : Equiv.Perm (Fin 5)),
    (∀ i, kind (π i) = kind i) ∧ ∀ i, A.hit (π i) ∈ boxAround (u i) h}

def nucleus (z : Site) (h : ℕ) : Set Config :=
  {ω | ∃ x ∈ boxAround z h, ω x = true ∧ ω ∈ centre x h}

structure Branch (z : Site) (R m h N : ℕ) (u : Fin 5 → Site) extends Trials h N where
  way : ∀ i, route (nodes i) h (u i) (stop z h (!(kind i)) (corner i))
  last : ∀ i, stop z h (!(kind i)) (corner i) ∈ nodes i
  room : ∀ i, tube (nodes i) h ⊆ boxAround z (R+9*h) \ boxAround z h
  localize : ∀ i, ∀ x ∈ tube (nodes i) h, R ≤ latticeDist z x →
    latticeDist (u i) x + h ≤ 2*m
  protect : ∀ i, ∀ x ∈ boxAround z h, Disjoint (tube (nodes i) h) (innerStrip x h (kind i))

end KiwiLean.R404.Triangular.Five
