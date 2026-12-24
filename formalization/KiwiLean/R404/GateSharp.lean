import KiwiLean.R404.GateCriticalLower
import KiwiLean.R404.CutSeparation
import KiwiLean.R404.CutPrice

/-! The sharp disk asymptotic alone gives the critical gate lower bound.
A bad cut costs an arbitrarily small probability independently of the
arms near the origin. On a good cut every pair of stopped arms separates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal Clock Shore
open scoped Classical Topology

theorem spaced_safe {R m r n s : ℕ} (size : 4 ≤ s) (lo : 8*s ≤ R) (hi : R ≤ 10*s)
    (mesh : Mesh R m r n) :
    alternating (diskExit (40*(s:ℝ))) ⊆ spaced R m ∪
      (alternating (diskExit s) ∩ unsafeCut R m r n) := by
  rintro ω ⟨A⟩
  by_cases bad : ω ∈ unsafeCut R m r n
  · exact Or.inr ⟨alternating_mono
      (fun x (hx : 40*(s:ℝ) ≤ euclideanRadius x) => show (s:ℝ) ≤ euclideanRadius x by
        linarith [Nat.cast_nonneg (α:=ℝ) s]) ⟨A⟩,bad⟩
  choose t far road using A.reaches
  have last (i : Fin 4) : 2*R ≤ latticeDist 0 (t i) := by
    have low : 40*(s:ℝ) ≤ euclideanRadius (t i) := far i
    have : 20*s ≤ latticeDist 0 (t i) := by
      exact_mod_cast (show 20*(s:ℝ) ≤ (latticeDist 0 (t i):ℝ) by
        linarith only [low,euclideanRadius_le_two_latticeDist_zero (t i)])
    omega
  have near (j : Fin 6) : latticeDist 0 (neighbor j) = 1 := by fin_cases j <;> rfl
  let P (i : Fin 4) := Classical.choice (sliced (inner := true) (R := R) (road i)
    (by simp [firstSide,near]; omega) (by have := last i; simp [firstSide]; omega))
  let G : Threads ω {z | latticeDist 0 z = R} :=
    { A with
      region := fun i => (P i).region
      disjoint := fun {i j} h => (A.disjoint h).mono (P i).sub (P j).sub
      colored := fun i z hz => A.colored i z ((P i).sub hz)
      reaches := fun i => ⟨_,(P i).on_edge,(P i).walk⟩ }
  refine Or.inl ⟨G,fun i => (P i).inside,?_⟩
  intro i j ne x hx edge y hy
  have high : latticeDist 0 x ≤ R := (P i).inside hx
  exact (P i).separated (P j) (A.disjoint ne)
    (fun z hz => (A.colored i z hz).2) (fun z hz => (A.colored j z hz).2)
    (Or.inl (by rw [near]; omega)) (Or.inr (last i)) (Or.inl (by rw [near]; omega))
    mesh bad hx edge (by omega) hy

theorem spaced_sharp {d : ℝ} (dp : 0 < d) (sharp : Sharp (fun R => Clock.weight (diskExit R)) d) :
    ∃ C : ℕ, 32 ≤ C ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ R : ℕ in atTop,
      a ≤ (siteLaw critical).real (spaced R (R/C)) * (R:ℝ)^(5/4:ℝ) := by
  let a := (d / (40:ℝ)^(5/4:ℝ))/4
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨n,np,ready⟩ := unsafe_price (ε:=a/(2*d)) (by positivity)
  have low := ((sharp.dilate (by norm_num : (0:ℝ)<40)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_nhds (show 2*a < d / (40:ℝ)^(5/4:ℝ) by unfold a at *; linarith))
  have hi := (sharp.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_lt_nhds (show d < 2*d by linarith))
  obtain ⟨T,fromT⟩ := eventually_atTop.mp (low.and hi)
  refine ⟨n,np,a,ap,?_⟩
  filter_upwards [ready,eventually_ge_atTop (8*T+32)] with R cut big
  obtain ⟨r,mesh,cost⟩ := cut
  let s := R/8
  have sp : 4 ≤ s := by unfold s; omega
  have lo : 8*s ≤ R := by unfold s; omega
  obtain ⟨lower,upper⟩ := fromT s (by unfold s; omega)
  change 2*a < Clock.weight (diskExit (40*(s:ℝ))) * (s:ℝ)^(5/4:ℝ) at lower
  change Clock.weight (diskExit s) * (s:ℝ)^(5/4:ℝ) < 2*d at upper
  have off : Disjoint (boxAround 0 (3*s)) (Shore.band R) := by
    apply Set.disjoint_left.mpr
    intro x h g
    have u : latticeDist 0 x ≤ 3*s := h
    have := g.1
    omega
  have pay := (measureReal_mono (μ:=siteLaw critical)
    (spaced_safe sp lo (by unfold s; omega) mesh)).trans (measureReal_union_le ..)
  rw [measureReal_inter_of_reads critical (finite_boxAround 0 (3*s)) (band_finite R)
    off (inner_reads s sp) (unsafe_reads mesh)] at pay
  have combined := mul_le_mul upper.le cost measureReal_nonneg (by positivity)
  rw [mul_div_cancel₀ _ (by positivity : 2*d ≠ 0)] at combined
  have paid := mul_le_mul_of_nonneg_right pay (Real.rpow_nonneg (Nat.cast_nonneg s) (5/4:ℝ))
  have sm : (s:ℝ)^(5/4:ℝ) ≤ (R:ℝ)^(5/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show s ≤ R by omega)) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left sm measureReal_nonneg)
  unfold Clock.weight at lower combined
  linarith only [paid,combined,lower]

theorem critical_lower_sharp {d : ℝ} (dp : 0 < d)
    (sharp : Sharp (fun R => Clock.weight (diskExit R)) d) : CriticalLower :=
  critical_lower_of_spacing (spaced_sharp dp sharp) square_routing

#print axioms spaced_sharp
#print axioms critical_lower_sharp
end KiwiLean.R404.Triangular.Nolin.Gates
