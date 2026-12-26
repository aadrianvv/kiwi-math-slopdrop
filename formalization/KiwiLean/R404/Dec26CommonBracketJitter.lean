import KiwiLean.R404.Dec26FixedJitterTelescope
/-! Dense-in-mesh read stability from one-sided geometric inclusions.
Neither individual marginal convergence nor convergence of joint
probabilities is used. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory Filter
open scoped Classical Topology BigOperators
noncomputable section

theorem same_field_two_misses {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {A B C:Set Ω}(am:MeasurableSet A)(bm:MeasurableSet B)(cm:MeasurableSet C)
    {δ:ℝ}(ma:μ.real (A\C)≤δ)(mb:μ.real (B\C)≤δ):
    μ.real {ω|¬(ω∈A↔ω∈B)}≤2*μ.real C-μ.real A-μ.real B+4*δ:=by
  have one (D:Set Ω)(dec:MeasurableSet D)(miss:μ.real (D\C)≤δ):
      μ.real ((D\C)∪(C\D))≤μ.real C-μ.real D+2*δ:=by
    have d:=measureReal_sdiff_add_inter (μ:=μ) (s:=D) cm
    have c:=measureReal_sdiff_add_inter (μ:=μ) (s:=C) dec
    rw [inter_comm C D] at c
    exact (measureReal_union_le ..).trans (by linarith)
  have incl:{ω|¬(ω∈A↔ω∈B)}⊆((A\C)∪(C\A))∪((B\C)∪(C\B)):=by
    intro ω bad
    by_cases a:ω∈A <;> by_cases b:ω∈B <;> by_cases c:ω∈C <;> simp_all
  exact (measureReal_mono (μ:=μ) incl).trans ((measureReal_union_le ..).trans
    (by linarith only [one A am ma, one B bm mb]))

theorem jitter_mean_from_one_sided {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (E:ℕ→Set Ω)(me:∀i,MeasurableSet (E i))(u:ℕ→ℕ)(L:ℕ)(width:∀n,u n≤L)
    (slow:∀δ:ℝ,0<δ→∀A:ℕ,∀ᶠn:ℕ in atTop,∀t≤A,μ.real (E n)≤μ.real (E (n+t))+δ)
    (sand:∀δ:ℝ,0<δ→∃a:ℕ,∀ᶠn:ℕ in atTop,∃C:Set Ω,MeasurableSet C∧
      μ.real C=μ.real (E (n+a*u n)) ∧ μ.real ((E n)\C)≤δ ∧ μ.real ((E (n+u n))\C)≤δ):
    Tendsto (fun N:ℕ=>(∑i∈Finset.range N,μ.real {ω|¬(ω∈E i↔ω∈E (i+u i))})/(N:ℝ))
      atTop (𝓝 0):=by
  apply little_mean_of_forward_prices _ (fun n=>μ.real (E n))
    (fun _=>⟨measureReal_nonneg,measureReal_le_one⟩) (fun _=>⟨measureReal_nonneg,measureReal_le_one⟩)
  intro ε ep
  have dp:0<ε/8:=by linarith
  obtain ⟨a,com⟩:=sand _ dp
  let T:=a*L
  refine ⟨T,2,by norm_num,?_⟩
  obtain ⟨M,ok⟩:=eventually_atTop.mp (slow _ dp (max T L))
  filter_upwards [com,eventually_ge_atTop M] with n core big
  obtain ⟨C,cm,eq,l,r⟩:=core
  have lo:=ok n big (u n) ((width n).trans (le_max_right ..))
  have sub:a*u n≤T:=Nat.mul_le_mul_left _ (width n)
  have hi:=ok (n+a*u n) (by omega) (T-a*u n) ((Nat.sub_le ..).trans (le_max_left ..))
  rw [show n+a*u n+(T-a*u n)=n+T by omega] at hi
  have base:=same_field_two_misses μ (me _) (me _) cm l r
  linarith only [base,eq,lo,hi,ep]

#print axioms same_field_two_misses
#print axioms jitter_mean_from_one_sided
end
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
