import KiwiLean.R404.DriveArcUniform
import KiwiLean.R404.DriveArcUnit

/-! A level of a recursive observation can store an entire finite family
of painted arcs. Their common wiring for the next level can be any
superset of all their exterior white sites. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

variable {g : ℕ → Set Site → Config → ℝ} {a L e : ℝ} {f : Config → ℝ}

variable {ι : Type}

structure Bundle (ι : Type) (V : Set Site) where
  chart : Pointed V
  marks : ι → Mark chart

namespace Bundle

variable (T : Bundle ι V)

def value (s : Finset ι) (G : ι → Set ℂ → ℝ) (ω : Config) :=
  ∏ i ∈ s, G i (T.chart.relative '' tileRegion ((T.marks i).body ω))

theorem exterior (s : Finset ι) (G : ι → Set ℂ → ℝ)
    (sub : ∀ i ∈ s, (T.marks i).white ⊆ W) : Exterior V W (T.value s G) := by
  intro ω ν he
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Mark.body,region_stable (sub i hi) he]

theorem unit (s : Finset ι) {G : ι → Set ℂ → ℝ}
    (good : ∀ i D, G i D ∈ Icc (0:ℝ) 1) (ω : Config) :
    T.value s G ω ∈ Icc (0:ℝ) 1 := by
  unfold value
  exact ⟨Finset.prod_nonneg (fun _ _ => (good _ _).1),
    Finset.prod_le_one₀ (fun _ _ => (good _ _).1) (fun _ _ => (good _ _).2)⟩

abbrev Rule (ι : Type) := ℕ → ∀ V, Domain V → Bundle ι V

def sample (R : Rule ι) (s : Finset ι) (H : ℕ → ι → Set ℂ → ℝ)
    (n : ℕ) (V : Set Site) (ω : Config) :=
  if d : Domain V then (R n V d).value s (H n) ω else 0

def Widths (R : Rule ι) (w : ι → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ n : ℕ, A ≤ n → ∀ V, ∀ d : Domain V, A ≤ radius V →
    ∀ i, dist ((R n V d).marks i).width (w i) ≤ ε

theorem law [Nonempty ι] (s : Finset ι) (w : ι → ℝ)
    {G : ι → Set ℂ → ℝ} {H : ℕ → ι → Set ℂ → ℝ}
    (test : ∀ i, VariableTest (fun n => H n i) (G i)) :
    ∃ L, ∀ R : Rule ι, Widths R w → Continuation (sample R s H) L := by
  obtain ⟨L,est⟩ := uniform_joint s w test
  refine ⟨L,fun R width => UniformMean.continuation ?_ ?_ ?_⟩
  · intro ε ep
    obtain ⟨A,p,cmp⟩ := est ε ep
    obtain ⟨B,h⟩ := width _ (inv_pos.mpr p)
    refine ⟨max A B,?_⟩
    intro n late U d big
    obtain ⟨l,m⟩ := max_le_iff.mp late
    obtain ⟨r,t⟩ := max_le_iff.mp big
    simp only [sample,dite_eq_left d]
    exact cmp _ d r _ _ (h n m U d t) n l
  · intro n V ω ν he
    unfold sample
    split
    · rename_i d
      have sub (i : ι) : ((R n V d).marks i).white ⊆ Vᶜ :=
        fun _ m v => Set.disjoint_left.mp ((R n V d).marks i).paint.separate v m
      exact ((R n V d).exterior s (H n) (fun i _ => sub i)).locality ω ν he
    rfl
  intro n V ω
  unfold sample
  split
  · exact unit _ _ (fun i => (test i).unit n) _
  exact ⟨le_rfl,zero_le_one⟩

#print axioms law

end Bundle

end Shadow

end
end KiwiLean.R404.Triangular.Drive
