import KiwiLean.R552.QuadraticEnergy

/-! Exact insertion pairing with a test unchanged by a single toggle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def selectedFlag (e : Sym2 V) (M : Finset (Sym2 V)) : ℝ :=
  if e ∈ M then 1 else 0

def vacantPairFlag (u v : V) (M : Finset (Sym2 V)) : ℝ :=
  if u ∈ free M ∧ v ∈ free M then 1 else 0

def centeredToggle (x : ℝ) (u v : V) (M : Finset (Sym2 V)) : ℝ :=
  selectedFlag s(u,v) M - x * vacantPairFlag u v M

theorem gibbsMean_toggle_centered {u v : V} (he : G.Adj u v) (x : ℝ)
    (F : Finset (Sym2 V) → ℝ)
    (hF : ∀ M : Matching G, u ∈ free M.1 → v ∈ free M.1 →
      F (insert s(u,v) M.1) = F M.1) :
    gibbsMean G x (fun M => centeredToggle x u v M * F M) = 0 := by
  have hd := gibbsMean_congr G x
    (f := fun M => centeredToggle x u v M * F M)
    (g := fun M => (if s(u,v) ∈ M then F M else 0) +
      (-x) * (if u ∈ free M ∧ v ∈ free M then F M else 0))
    (fun M => by
      unfold centeredToggle selectedFlag vacantPairFlag
      split_ifs <;> ring)
  rw [hd, gibbsMean_add, gibbsMean_const_mul, gibbsMean_insert G he x F]
  have H := gibbsMean_congr G x
    (f := fun M => if u ∈ free M ∧ v ∈ free M then F (insert s(u,v) M) else 0)
    (g := fun M => if u ∈ free M ∧ v ∈ free M then F M else 0)
    (fun M => by
      split_ifs with h
      · exact hF M h.1 h.2
      · rfl)
  rw [H]
  ring

#print axioms gibbsMean_toggle_centered
end KiwiLean.R552
