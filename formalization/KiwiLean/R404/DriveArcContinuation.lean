import KiwiLean.R404.DriveArcRestart
import KiwiLean.R404.DriveArcRetained

/-! Uniform decorrelation from the exterior information for a
convergent family of interior tests. The same field drives both tests. -/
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

def UniformMean (g : ℕ → Set Site → Config → ℝ) (L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ n : ℕ, A ≤ n → ∀ V, Domain V → A ≤ radius V →
    dist (∫ ω, g n V ω ∂crit) L < ε

structure Continuation (g : ℕ → Set Site → Config → ℝ) (L : ℝ) : Prop where
  read : ∀ n B, Reads B (g n B)
  unit : ∀ n B ω, g n B ω ∈ Icc (0:ℝ) 1
  bound : L ∈ Icc (0:ℝ) 1
  uniform : UniformMean g L

theorem unit_mul {x y : ℝ} (u : x ∈ Icc (0:ℝ) 1) (v : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg u.1 v.1,(mul_le_of_le_one_left v.1 u.2).trans v.2⟩

theorem unit_mean (fin : B.Finite) (read : Reads B f) (unit : ∀ ω, f ω ∈ Icc (0:ℝ) 1) :
    (∫ ω, f ω ∂crit) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun ω => (unit ω).1),?_⟩
  have cmp := integral_mono (read.integrable fin) (integrable_const (1:ℝ)) fun ω => (unit ω).2
  simpa only [integral_const,probReal_univ,one_smul] using cmp

theorem Continuation.cost (law : Continuation g L) (ep : 0 < e) :
    ∃ R : ℝ, ∀ n : ℕ, R ≤ n → ∀ V W : Set Site, Domain V → R ≤ radius V → Disjoint V W →
    ∀ f : Config → ℝ, Exterior V W f → (∀ ω, f ω ∈ Icc (0:ℝ) 1) →
      dist (∫ ω, f ω * g n (region V W ω) ω ∂crit) ((∫ ω, f ω ∂crit) * L) ≤ e := by
  obtain ⟨A,est⟩ := law.uniform _ (half_pos ep)
  obtain ⟨c,R,cp,_,good⟩ := radius_tail (half_pos ep)
  refine ⟨max (max R A) (A/c),?_⟩
  intro n late V W dom big sep f ext u
  obtain ⟨h,lo⟩ := max_le_iff.mp big
  obtain ⟨E,me,small,safe⟩ := good V dom ((le_max_left _ _).trans h)
  let m := fun ω => ∫ ν, g n (region V W ω) ν ∂crit
  have localM : Reads V m := fun ω ν he => by simp only [m,region_local (W:=W) ω ν he]
  have um (ω) : m ω ∈ Icc (0:ℝ) 1 := unit_mean (dom.1.subset (inside V W ω))
    (law.read n _) (law.unit n _)
  have mf := finite_local_measurable dom.1 ext.locality
  rw [restart dom.1 ext _ (law.read n),← integral_mul_const,Real.dist_eq]
  refine (bounded_mean (mf.mul (finite_local_measurable dom.1 localM)) (mf.mul measurable_const)
    (fun ω => unit_mul (u ω) (um ω)) (fun ω => unit_mul (u ω) law.bound) me
      (half_pos ep).le ?_).trans ((add_le_add le_rfl small).trans_eq (add_halves e))
  intro ω clear
  obtain ⟨d,r⟩ := safe ω clear W sep
  change |f ω * m ω - f ω * L| ≤ e/2
  rw [← mul_sub,abs_mul,abs_of_nonneg (u ω).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (u ω).2).trans
  rw [← Real.dist_eq]
  have ab := (le_max_right R A).trans (le_max_left _ (A/c))
  rw [mul_comm] at r
  exact (est n (ab.trans late) _ d (((div_le_iff₀ cp).mp lo).trans r)).le

#print axioms Continuation.cost

end Shadow

end
end KiwiLean.R404.Triangular.Drive
