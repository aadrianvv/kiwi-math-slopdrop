import KiwiLean.R404.FillCount

/-! # The prescribed long annuli can be tested by counting components -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {k : ℕ} {e γ ρ : ℝ} {y : Tuple k}
open Snapshot
open scoped Topology
open KiwiLean.R398.Arm.Transform.Stop.Peel

def countPlate (S : Finset Index) (γ p : ℝ) : Experiment :=
  fun A r t B n => coat A r ⁻¹' (guard S B γ p n ∩ crossings A r t)

def counted (e γ ρ δ η : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  Bridge.probe (holes (ρ*R) ⌊η*R⌋₊ A) (countPlate S γ p A ⌊δ*R⌋₊ (microRadius e R) B n)

theorem count_outside {A : Finset Site} {r : ℕ} (sep : Spaced A (r+1)) (t : ℕ) (S : Finset Index)
    (B : Finset Site) (γ p : ℝ) (n : ℕ) : Outside A r (countPlate S γ p A r t B n) := by
  have fin : (disks t A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
  apply coat_outside sep ((touch S p n).finite_toSet.union fin)
  intro w v eq
  apply and_congr
  · apply touch_reads
    intro z hz
    simp only [mask,eq (Or.inl hz)]
  apply forall₂_congr
  intro i hi
  apply spans_congr
  intro z hz
  exact eq (x:=i+z) (Or.inr (mem_iUnion₂.mpr ⟨i,hi,(origin_dist_moved i z).trans_le hz.1⟩))

theorem count_approx {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts)
    (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (inside : interior y) (free : clean γ e y) (S : Finset Index) (p : ℝ)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ B,
      |readout e γ ρ δ η S B y p n - counted e γ ρ δ η S B y p n| ≤ ε := by
  have cp : 0 < ε/3 := by positivity
  have left := transfer_approx dp order gp pos small dist inside free zero_lt_one
    (plate S γ p) (countPlate S γ p) (fun {_ _ _ _ _ _ _ _} _ C _ _ h =>
      ⟨h.1,C.count.mp (C.long.mpr h.2)⟩) cp
  have right := transfer_approx dp order gp pos small dist inside free zero_lt_one
    (countPlate S γ p) (plate S γ p) (fun {_ _ _ _ _ _ _ _} _ C _ _ h =>
      ⟨h.1,C.long.mp (C.count.mpr h.2)⟩) cp
  filter_upwards [left,right,self_mem_nhdsWithin,
    (eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds] with δ first last del tiny
  have del : 0 < δ := del
  filter_upwards [readout_approx (e:=e) dp order charts gp pos del tiny dist cp,
    annular_scale dp order charts pos del k cp] with η raw test
  filter_upwards [first,last,raw,separated_disks gp pos dist,mesh_big.eventually test]
    with n l h m sep mix
  intro B
  have le : ⌊δ*meshRadius n⌋₊ ≤ ⌊3*ρ*meshRadius n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (mesh_pos n).le)
  have cut : Spaced (Finset.univ.image (points γ n y)) (⌊δ*meshRadius n⌋₊+1) :=
    fun i hi j hj ne => le_trans (by omega : ⌊δ*meshRadius n⌋₊+1 ≤ 2*⌊3*ρ*meshRadius n⌋₊+1)
      (sep i hi j hj ne)
  have direct : |cost e γ ρ δ y (countPlate S γ p) B n - counted e γ ρ δ η S B y p n| ≤ ε/3 :=
    mix (Finset.card_image_le.trans (by simp)) sep (count_outside cut ..)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (m S B p),abs_le.mp direct,l B,h B]

#print axioms count_approx
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
