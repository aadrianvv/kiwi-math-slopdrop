import KiwiLean.S0047.TargetSquareFibers

/-! A Parseval budget for squared-class characters using the largest *fibre
multiplicity*, not the sum of all pointwise centralizer estimates. Both the
input class set and the list of pinned square images may be arbitrary. The
integer capacity comparison avoids division by a class size. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Total input mass lying over one output class. For full conjugacy classes,
division by the output class size is the number of roots of one group element. -/
def rootMass (a : Finset ι) (w : ι → ℕ) (sq : ι → ι) (q : ι) : ℤ :=
  ∑ i ∈ a with sq i=q, (w i : ℤ)

def pinnedRootEnergy (a h : Finset ι) (w : ι → ℕ) (sq : ι → ι) (x : ι → ℤ) :=
  ∑ q ∈ h, rootMass a w sq q * (x q)^2

theorem root_energy_regroup {a s : Finset ι} {w : ι → ℕ} {sq : ι → ι} (x : ι → ℤ)
    (inside : ∀ i ∈ a, sq i ∈ s) : norm a w (x ∘ sq) = pinnedRootEnergy a s w sq x := by
  change (∑ i ∈ a, (w i:ℤ) * (x (sq i))^2) = _
  rw [← Finset.sum_fiberwise_of_maps_to inside (fun i => (w i:ℤ) * (x (sq i))^2)]
  unfold pinnedRootEnergy
  apply Finset.sum_congr rfl
  intro q _
  rw [rootMass,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- The selected square images cost exactly their true source energy. On every
other image the root count is at most R, so their *joint* energy is charged
only R times the remaining norm. For restricted input sets `a` this remains
valid even when the fibre counts are unknown rational class-weight ratios. -/
theorem root_fibre_parseval {a s h : Finset ι} {w v : ι → ℕ} {sq : ι → ι} {x : ι → ℤ}
    {R N : ℤ} (inside : ∀ i ∈ a, sq i ∈ s) (sub : h ⊆ s) (total : norm s v x=N)
    (cap : ∀ q ∈ s \ h, rootMass a w sq q ≤ R*(v q:ℤ)) :
    norm a w (x ∘ sq) ≤ pinnedRootEnergy a h w sq x + R*(N-norm h v x) := by
  have en : norm (s\h) v x + norm h v x = norm s v x := Finset.sum_sdiff sub
  have pay : pinnedRootEnergy a (s\h) w sq x + pinnedRootEnergy a h w sq x =
      pinnedRootEnergy a s w sq x := Finset.sum_sdiff sub
  have e : N - norm h v x = norm (s\h) v x := by omega
  have cold : pinnedRootEnergy a (s\h) w sq x ≤ R * norm (s\h) v x := by
    unfold pinnedRootEnergy norm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    calc
      _ ≤ (R*(v q:ℤ))*(x q)^2 := mul_le_mul_of_nonneg_right (cap q hq) (sq_nonneg _)
      _ = _ := mul_assoc _ _ _
  rw [root_energy_regroup x inside,←pay,e]
  linarith

/-- The consequent twist bound retains actual cancellation in a future
separate exact summand and uses the sparse root bill only on the rest. -/
theorem root_twist_square {a s h : Finset ι} {w v : ι → ℕ} {sq : ι → ι} {x y : ι → ℤ}
    {R N : ℤ} (inside : ∀ i ∈ a, sq i ∈ s) (sub : h ⊆ s) (total : norm s v x=N)
    (cap : ∀ q ∈ s \ h, rootMass a w sq q ≤ R*(v q:ℤ)) :
    (pair a w (x ∘ sq) y)^2 ≤
      (pinnedRootEnergy a h w sq x + R*(N-norm h v x))*norm a w y := by
  have nonneg : 0 ≤ norm a w y := Finset.sum_nonneg fun i _ => by positivity
  exact (cs (s:=a) (w:=w) (x:=x ∘ sq) (b:=y)).trans
    (mul_le_mul_of_nonneg_right (root_fibre_parseval inside sub total cap) nonneg)

#print axioms root_fibre_parseval
#print axioms root_twist_square
end KiwiLean.S0047.TargetSquareFibers
