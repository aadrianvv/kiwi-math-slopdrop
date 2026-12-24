import KiwiLean.R404.SquareWires

/-! Five disjoint connections with prescribed starting neighbours. -/
namespace KiwiLean.R404.Triangular.Switch
open Set

theorem patch_wires_five {R h : ℕ} (a : Fin 5 → Site) (pos : 1 ≤ h)
    (radius : ∀ i, latticeDist 0 (a i) = R)
    (sep : Pairwise fun i j => 100*h < latticeDist (a i) (a j))
    (margin : ∀ i, min (a i).1.natAbs (a i).2.natAbs + 100*h < R) :
    ∃ (σ : Equiv.Perm (Fin 5)) (V : Fin 5 → Set Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, V i ⊆ {q | 0 < hexRad q ∧ latticeDist 0 q < R ∧
        (hexRad q = 1 → q = Clock.neighbor (Fin.castLE (by decide : 5 ≤ 6) i))}) ∧
      (∀ i q, q ∈ V i → Walk (V i) (Clock.neighbor (Fin.castLE (by decide : 5 ≤ 6) i)) q) ∧
      ∀ i z, z ∈ boxAround (a (σ i)) h → latticeDist 0 z = R → ∃ t ∈ V i, adjacent t z :=
  patch_wires_general (by decide) a pos radius sep margin

#print axioms patch_wires_five
end KiwiLean.R404.Triangular.Switch
