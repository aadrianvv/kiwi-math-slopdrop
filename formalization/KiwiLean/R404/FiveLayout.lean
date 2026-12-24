import KiwiLean.R404.GateRimMetric
import KiwiLean.R404.GatePorts

/-! Five ordered arms with two open paths on the positive horizontal side. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five

def kind : Fin 5 → Bool := ![false,true,true,false,true]

def corner : Fin 5 → Bool := ![true,false,false,false,true]

def cyclic (r j : ℤ) := if j < 8*r then Nolin.Gates.rimAt r j else Nolin.Gates.rimAt r (j-8*r)

structure Layout (R m : ℕ) (x : Fin 5 → Site) where
  key : Fin 5 → ℤ
  bounds : ∀ i, 0 ≤ key i ∧ key i ≤ 16*(R:ℤ)
  gap : ∀ i j, i < j → key i + 2*(m:ℤ) ≤ key j ∧ key j + 2*(m:ℤ) ≤ key i + 8*(R:ℤ)
  loc : ∀ i, cyclic R (key i) = x i

structure Outside (Q m : ℕ) (x : Fin 5 → Site) where
  arc : Fin 5 → ℕ → Site
  start : ∀ i, arc i Q = x i
  radial : ∀ i r, Q ≤ r → latticeDist 0 (arc i r) = r
  speed : ∀ i r q, Q ≤ r → r ≤ q → latticeDist (arc i r) (arc i q) ≤ 64*(q-r)
  space : ∀ i j, i ≠ j → ∀ r, Q ≤ r → m ≤ latticeDist (arc i r) (arc j r)
  finish : ∀ i r, 6*Q ≤ r → arc i r = orientSite (!(kind i)) (corner i)
    ((r:ℤ),if i = 1 then -(Q:ℤ) else if i = 2 then (Q:ℤ) else 0)

structure Inside (R m : ℕ) (x : Fin 5 → Site) where
  arc : Fin 5 → ℕ → Site
  start : ∀ i, arc i (4*R) = x i
  radial : ∀ i r, r ≤ 4*R → latticeDist 0 (arc i r) = r
  speed : ∀ i r q, r ≤ q → q ≤ 4*R → latticeDist (arc i r) (arc i q) ≤ 64*(q-r)
  space : ∀ i j, kind i ≠ kind j → ∀ r, R ≤ r → r ≤ 4*R → m ≤ latticeDist (arc i r) (arc j r)
  finish : ∀ i r, r ≤ R → arc i r = orientSite (!(kind i)) (corner i) ((r:ℤ),0)

end KiwiLean.R404.Triangular.Five
