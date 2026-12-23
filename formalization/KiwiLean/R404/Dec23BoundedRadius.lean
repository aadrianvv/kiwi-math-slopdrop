import KiwiLean.R404.TriangularShell
/-! An actual bounded-radius shell has a uniform finite volume support for all
Bernoulli parameters. This closes the microscopic dyadic scales not divisible
by four in the Fourier-scale construction, at every difference order. -/
noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal Classical Real
namespace KiwiLean.R404.Triangular
private theorem small_shell_support {r:ℝ} (hr:0<r) (p:Set.Icc (0:ℝ) 1) {n:ℕ} (hn:(latticeBox (2*r)).ncard<n):
    shellMass p r n=0:=by
  change (siteLaw p).real (shellFiber (radialShell clusterRadius r) clusterVolume n)=0
  have E:shellFiber (radialShell clusterRadius r) clusterVolume n=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hit,vol⟩
    have le:=truncatedVolume_le_boxCount (2*r) ω
    rw [←truncatedVolume_eq_on_shell hr.le hit,vol] at le
    exact (not_le_of_gt hn) (by exact_mod_cast le)
  rw [E,measureReal_empty]

private theorem diff_vanish (q:ℕ→ℝ) (N:ℕ) (h:∀n,N<n→q n=0) (j n:ℕ) (hn:N<n) : diff j q n=0:=by
  induction j generalizing n with
  | zero=>exact h n hn
  | succ j ih=>rw [diff,ih (n+1) (by omega),ih n hn,sub_zero]

private theorem diff_prob_le (p:Set.Icc (0:ℝ) 1) (r:ℝ) (j n:ℕ):|diff j (shellMass p r) n| ≤ (2:ℝ)^j:=by
  induction j generalizing n with
  | zero=>
    change |(siteLaw p).real _| ≤ 2^0
    rw [abs_of_nonneg measureReal_nonneg,pow_zero]
    exact measureReal_le_one
  | succ j ih=>
    rw [diff,pow_succ]
    exact (abs_sub _ _).trans ((add_le_add (ih (n+1)) (ih n)).trans_eq (by ring))

theorem fixed_small_radius_shell (r:ℝ) (hr:0<r) (j:ℕ) (D e:ℝ):
    ∃C:ℝ,0≤C ∧ ∀(p:Set.Icc (0:ℝ) 1) (n:ℕ),0<n→
      |diff j (shellMass p r) n|≤C*r^(-e)*min 1 ((r^volumeExponent/(n:ℝ))^D) := by
  let N:=(latticeBox (2*r)).ncard
  let w (n:ℕ):ℝ:=r^(-e)*min 1 ((r^volumeExponent/(n:ℝ))^D)
  have pos (n:ℕ) (hn:0<n):0<w n:=by
    have pp:0<(n:ℝ):=by exact_mod_cast hn
    exact mul_pos (Real.rpow_pos_of_pos hr _) (lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hr _) pp) _))
  let C:=∑ n ∈ Finset.Icc 1 N,(2:ℝ)^j/w n
  have C0:0≤C:=Finset.sum_nonneg (fun n nh=>div_nonneg (by positivity) (pos n (Finset.mem_Icc.mp nh).1).le)
  refine ⟨C,C0,?_⟩
  intro p n hn
  rw [mul_assoc]
  change _ ≤ C*w n
  by_cases small:n≤N
  · have entry:(2:ℝ)^j/w n≤C:=Finset.single_le_sum (f:=fun a=>(2:ℝ)^j/w a)
      (fun a ha=>div_nonneg (by positivity) (pos a (Finset.mem_Icc.mp ha).1).le)
      (Finset.mem_Icc.mpr ⟨hn,small⟩)
    exact (diff_prob_le p r j n).trans ((div_le_iff₀ (pos n hn)).mp entry)
  · rw [diff_vanish _ N (fun _ q=>small_shell_support hr p q) j n (lt_of_not_ge small),abs_zero]
    exact mul_nonneg C0 (pos n hn).le

#print axioms fixed_small_radius_shell
end KiwiLean.R404.Triangular
