import KiwiLean.R404.FillCoatGuard
import KiwiLean.R404.FillLimit

/-! # Two-sided error for a test with ordinary painted crossings -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {k : ℕ} {e γ ρ : ℝ} {y : Tuple k}
open Snapshot
open scoped Topology
open KiwiLean.R398.Arm.Transform.Stop.Peel

def raw (S : Finset Index) (γ p : ℝ) : Experiment :=
  fun A _ t B n => guard S B γ p n ∩ hit A t

def plate (S : Finset Index) (γ p : ℝ) : Experiment :=
  fun A r t B n => colored A r t S B γ p n

def readout (e γ ρ δ η : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  Bridge.probe (holes (ρ*R) ⌊η*R⌋₊ A) (colored A ⌊δ*R⌋₊ (microRadius e R) S B γ p n)

theorem raw_eq (e γ ρ δ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (n : ℕ) :
    cost e γ ρ δ y (raw S γ p) B n = conditional e γ ρ S B y p n := by
  unfold cost raw Bridge.probe
  simp only [inter_comm (exits _ _) (_ ∩ _)]
  rfl

theorem plate_cost {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (inside : interior y) (free : clean γ e y) (S : Finset Index)
    {p q : ℝ} (pp : 0 < p) (pq : p < q) (q1 : q < 1)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ B,
      conditional e γ ρ S B y p n ≤ cost e γ ρ δ y (plate S γ q) B n + ε ∧
      cost e γ ρ δ y (plate S γ p) B n ≤ conditional e γ ρ S B y q n + ε := by
  obtain ⟨u,up,move⟩ := coat_guard S k pp pq q1
  have left := transfer_approx dp order gp pos small dist inside free up
    (raw S γ p) (plate S γ q) (fun {_ B _ _ _ _ _ _} card C fine cell h =>
      ⟨(move (B:=B) card (Finset.Subset.refl _) C fine cell).1 h.1,C.long.mp h.2⟩) ep
  have right := transfer_approx dp order gp pos small dist inside free up
    (plate S γ p) (raw S γ q) (fun {_ B _ _ _ _ _ _} card C fine cell h =>
      ⟨(move (B:=B) card (Finset.Subset.refl _) C fine cell).2 h.1,C.long.mpr h.2⟩) ep
  filter_upwards [left,right] with δ l r
  filter_upwards [l,r] with n a b
  intro B
  rw [← raw_eq e γ ρ δ,← raw_eq e γ ρ δ S B y q]
  exact ⟨a B,b B⟩

theorem readout_approx {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts)
    {δ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) (del : 0 < δ) (small : δ < ρ)
    (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ S B t,
      |cost e γ ρ δ y (plate S γ t) B n - readout e γ ρ δ η S B y t n| ≤ ε := by
  filter_upwards [annular_scale dp order charts pos del k ep] with η test
  filter_upwards [separated_disks gp pos dist,mesh_big.eventually test] with n sep mix
  intro S B t
  have le : ⌊δ*meshRadius n⌋₊ ≤ ⌊3*ρ*meshRadius n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (mesh_pos n).le)
  have cut : Spaced (Finset.univ.image (points γ n y)) (⌊δ*meshRadius n⌋₊+1) :=
    fun i hi j hj ne => le_trans (by omega : ⌊δ*meshRadius n⌋₊+1 ≤ 2*⌊3*ρ*meshRadius n⌋₊+1)
      (sep i hi j hj ne)
  exact mix (Finset.card_image_le.trans (by simp)) sep (colored_outside cut ..)

#print axioms plate_cost
#print axioms readout_approx
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
