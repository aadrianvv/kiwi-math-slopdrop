import KiwiLean.R404.Dec25CorridorTwoNormalizers
import KiwiLean.R404.Dec25CorridorCommonRoomLimit

/-! A one-sided comparison in the original critical coupling. The intermediary
test may change at each requested tolerance. The price is the sum of genuine
disagreement probabilities divided by the *actual* ring lower bound, with
no exponential charge in the number of observable bits. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology

private theorem sdiff_cost {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] (A B:Set Ω) : μ.real A ≤ μ.real B + μ.real (A  \  B) := by
  refine (measureReal_mono (s₂:=B∪(A \ B)) ?_).trans (measureReal_union_le ..)
  intro x mem
  by_cases b:x∈B
  · exact Or.inl b
  · exact Or.inr ⟨mem,b⟩

private theorem through_event {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] (A I B:Set Ω) :
    μ.real (A  \  B) ≤ μ.real (A  \  I) + μ.real (I  \  B) := by
  refine (measureReal_mono (s₂:=(A \ I)∪(I \ B)) ?_).trans (measureReal_union_le ..)
  rintro x ⟨a,b⟩
  by_cases mem:x∈I
  · exact Or.inr ⟨mem,b⟩
  · exact Or.inl ⟨a,mem⟩

theorem ratio_from_misses {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] (H E C D T Z:Set Ω) {c:ℝ}
    (cp:0<c)(lo:c≤μ.real C)(lowD:0<μ.real D)(inside:E⊆D) :
    μ.real H/μ.real C ≤ μ.real E/μ.real D +
      (μ.real (H \ T)+μ.real (T \ E)+μ.real (D \ Z)+μ.real (Z \ C))/c := by
  let A:=μ.real (H \ T)+μ.real (T \ E)
  let B:=μ.real (D \ Z)+μ.real (Z \ C)
  have ap:0≤A:=add_nonneg measureReal_nonneg measureReal_nonneg
  have bp:0≤B:=add_nonneg measureReal_nonneg measureReal_nonneg
  have h1:μ.real H-μ.real E≤A:=by linarith only [sdiff_cost μ H E,through_event μ H T E]
  have h2:μ.real D-μ.real C≤B:=by linarith only [sdiff_cost μ D C,through_event μ D Z C]
  have r0:0≤μ.real E/μ.real D:=div_nonneg measureReal_nonneg lowD.le
  have r1:μ.real E/μ.real D≤1:=(div_le_one lowD).mpr (measureReal_mono inside)
  have h3:(μ.real E/μ.real D)*(μ.real D-μ.real C)≤B:=by
    exact (mul_le_mul_of_nonneg_left h2 r0).trans ((mul_le_mul_of_nonneg_right r1 bp).trans_eq (one_mul B))
  have pos:=cp.trans_le lo
  have id:μ.real H/μ.real C-μ.real E/μ.real D =
      ((μ.real H-μ.real E)+(μ.real E/μ.real D)*(μ.real D-μ.real C))/μ.real C := by
    field_simp
    ring
  have up:=div_le_div₀ (add_nonneg ap bp) (add_le_add h1 h3) cp lo
  rw [←id] at up
  dsimp only [A,B] at up
  simp only [add_assoc] at up ⊢
  linarith only [up]

/-- Fixed-code primitive errors are required only one at a time, all on the
same underlying probability space. No joint convergence law is an input. -/
theorem conditional_two_mesh {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] (H E C:ℕ→Set Ω) (T Z:Set Ω) {c ε:ℝ} (cp:0<c)
    (lo:∀ᶠ n in atTop,c≤μ.real (C n))(sub:∀n,E n⊆C n)
    (hH:∀ᶠ n in atTop,μ.real (H n \ T)≤ε*c/4)
    (hE:∀ᶠ n in atTop,μ.real (T \ E n)≤ε*c/4)
    (hC:∀ᶠ n in atTop,μ.real (errors (C n) Z)≤ε*c/4) :
    ∀ᶠ ij:ℕ×ℕ in atTop, μ.real (H ij.1)/μ.real (C ij.1)≤μ.real (E ij.2)/μ.real (C ij.2)+ε := by
  have lt1:Tendsto (Prod.fst:ℕ×ℕ→ℕ) atTop atTop:=tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨(b,b),fun _ h=>h.1⟩
  have lt2:Tendsto (Prod.snd:ℕ×ℕ→ℕ) atTop atTop:=tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨(b,b),fun _ h=>h.2⟩
  filter_upwards [lt1.eventually lo,lt2.eventually lo,lt1.eventually hH,lt2.eventually hE,
    lt1.eventually hC,lt2.eventually hC] with ij l1 l2 h e c1 c2
  have b1:= (measureReal_mono (s₁:=Z \ C ij.1) (s₂:=errors (C ij.1) Z) Set.subset_union_right).trans c1
  have b2:= (measureReal_mono (s₁:=C ij.2 \ Z) (s₂:=errors (C ij.2) Z) Set.subset_union_left).trans c2
  have b:=ratio_from_misses μ (H ij.1) (E ij.2) (C ij.1) (C ij.2) T Z cp l1 (cp.trans_le l2) (sub _)
  have b':(μ.real (H ij.1 \ T)+μ.real (T \ E ij.2)+μ.real (C ij.2 \ Z)+μ.real (Z \ C ij.1))/c≤ε:= by
    apply (div_le_iff₀ cp).mpr
    linarith only [h,e,b1,b2]
  exact b.trans (add_le_add_right b' _)

#print axioms ratio_from_misses
#print axioms conditional_two_mesh
end KiwiLean.R404.GPSRoom
end

