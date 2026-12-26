import KiwiLean.S0047.TargetSquareSelective

/-! A uniform budget requiring no omitted source character entries. Use a single
floor on omitted supported targets and a classwise envelope for the squared-source twist. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*} [DecidableEq ι]

def budgetOn (t : Finset ι) (w : ι → ℕ) (x y : ι → ℤ) (N D : ℤ) :=
  pair t w (fun i => (x i)^2) y - D*(N - norm t w x)

/-- `U` may use e.g. the minimum of the squared source dimension and the squared-class
centralizer. Target and source characters themselves are needed only on the cut. -/
theorem kept_energy_both {s t : Finset ι} {w : ι → ℕ} {sq : ι→ι} {x y U : ι→ℤ} {N D : ℤ}
    (ht : t ⊆ s) (Nx : norm s w x = N) (Ny : norm s w y = N)
    (tail : ∀ i ∈ s \ t, x i=0 ∨ -D ≤ y i)
    (tw : ∀ i ∈ s, (x (sq i))^2 ≤ U i)
    (hp : 0 < budgetOn t w x y N D)
    (gap : (∑ i ∈ s, (w i:ℤ)*U i)*N < (budgetOn t w x y N D)^2) :
    0 < pair s w (fun i => (x i)^2) y + pair s w (x ∘ sq) y ∧
    0 < pair s w (fun i => (x i)^2) y - pair s w (x ∘ sq) y := by
  have nn : 0 ≤ N := by rw [←Ny]; exact Finset.sum_nonneg fun i _ => by positivity
  have nt : norm s w (x ∘ sq) ≤ ∑ i ∈ s, (w i:ℤ)*U i :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (tw i hi) (by positivity)
  have t2 := cs (s:=s) (w:=w) (x:=x ∘ sq) (b:=y)
  rw [Ny] at t2
  have q := t2.trans_lt ((mul_le_mul_of_nonneg_right nt nn).trans_lt gap)
  have lo := ordinary_cut_floor (w:=w) ht tail
  have eq : cutFloor s t w x y (-D) = budgetOn t w x y N D := by
    unfold cutFloor budgetOn
    rw [Nx]
    ring
  rw [eq] at lo
  have neg : -budgetOn t w x y N D < pair s w (x ∘ sq) y := by
    by_contra! h
    have H := pow_le_pow_left₀ hp.le (show budgetOn t w x y N D ≤ -pair s w (x ∘ sq) y by omega) 2
    nlinarith
  have pos : pair s w (x ∘ sq) y < budgetOn t w x y N D := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ hp.le h 2)) q
  omega

#print axioms kept_energy_both
end KiwiLean.S0047.TargetSquareFibers
