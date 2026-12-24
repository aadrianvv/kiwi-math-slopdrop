import KiwiLean.R404.MomentExits

/-! # Removing the microscopic normalizer with the single-disk law -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open Real

def conditional {k : ℕ} (e γ ρ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (t : ℝ) (i : ℕ) : ℝ :=
  let A := Finset.univ.image (points γ i y)
  let R := meshRadius i
  let G := exits (ρ*R) A
  (siteLaw half).real (guard S B γ t i ∩ hit A (microRadius e R) ∩ G) /
    (siteLaw half).real G

theorem conditional_range {k : ℕ} (e γ ρ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (t : ℝ) (i : ℕ) : conditional e γ ρ S B y t i ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg measureReal_nonneg measureReal_nonneg,div_le_one_of_le₀
    (measureReal_mono inter_subset_right) measureReal_nonneg⟩

def normalizer (γ ρ : ℝ) (i : ℕ) := magnify γ i * Clock.weight (Clock.diskExit (ρ*meshRadius i))

theorem normalizer_eq {γ ρ : ℝ} (pos : 0 < ρ) (i : ℕ) :
    normalizer γ ρ i = 2 * (scale γ i / meshRadius i)^2 / ρ^(5/4:ℝ) *
    (Clock.weight (Clock.diskExit (ρ*meshRadius i)) * (ρ*meshRadius i)^(5/4:ℝ)) := by
  let R := meshRadius i
  have rp : 0 < R := mesh_pos i
  have eq : R^(-(3/4:ℝ)) = R^(5/4:ℝ) / R^2 := by
    rw [← rpow_two,← rpow_sub rp,show (5/4-2:ℝ) = -(3/4) by norm_num]
  rw [normalizer,magnify,factor,mul_rpow pos.le (mesh_pos i).le]
  unfold R at eq
  rw [eq]
  have np := mesh_pos i
  field_simp

theorem normalized_limit {c : ℝ} (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    {γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) :
    Tendsto (normalizer γ ρ) atTop (𝓝 (2*γ^2/ρ^(5/4:ℝ)*c)) := by
  have eq := sharp.comp (mesh_big.const_mul_atTop pos)
  exact ((((scale_ratio gp).pow 2).const_mul 2).div_const _ |>.mul eq).congr
    (fun i => (normalizer_eq pos i).symm)

theorem conditional_eq {k : ℕ} {e γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) :
    ∀ᶠ i in atTop, ∀ S B t, fixed e γ S B y t i =
      (normalizer γ ρ i)^k * conditional e γ ρ S B y t i := by
  have sep (a b : Fin k) : ∀ᶠ i in atTop, a ≠ b →
      2*⌊3*ρ*meshRadius i⌋₊+1 ≤ latticeDist (points γ i y a) (points γ i y b) := by
    by_cases ne : a = b
    · exact Eventually.of_forall fun _ h => (h ne).elim
    filter_upwards [(dist_limit gp y a b).eventually_const_lt (dist ne)] with i hi
    intro _
    have far := (lt_div_iff₀ (mesh_pos i)).mp hi
    have le := Nat.floor_le (by have := mesh_pos i;positivity : 0 ≤ 3*ρ*meshRadius i)
    exact_mod_cast (show 2*(↑⌊3*ρ*meshRadius i⌋₊:ℝ) <
      ↑(latticeDist (points γ i y a) (points γ i y b)) by
      linarith only [le,far,mul_pos pos (mesh_pos i)])
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (sep a),
    mesh_big.eventually (eventually_ge_atTop (5/ρ))] with i big lo
  intro S B t
  let R := meshRadius i
  let A := Finset.univ.image (points γ i y)
  let L := ⌊3*ρ*R⌋₊
  let G := exits (ρ*R) A
  have rp := mesh_pos i
  have large : 5 ≤ ρ*R := by rw [mul_comm];exact (div_le_iff₀ pos).mp lo
  have sides : 2*(ρ*R+2) ≤ (L:ℝ) := by
    have near : 3*ρ*R < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [large,near]
  have deep : 2*(ρ*R) ≤ (microRadius e R:ℝ) := by
    have top : (↑⌊e*R⌋₊:ℝ) ≤ (microRadius e R:ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith only [top,Nat.lt_floor_add_one (e*R),mul_le_mul_of_nonneg_right small rp.le,large]
  have inj : Function.Injective (points γ i y) := by
    intro a b eq
    by_contra ne
    have h := big a b ne
    rw [eq,latticeDist_self] at h
    omega
  have sp : Spaced A (2*L+1) := by
    intro a ha b hb ne
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
    exact big j l (fun eq => ne (congrArg _ eq))
  have card : A.card = k :=
    (Finset.card_image_of_injective _ inj).trans (by simp)
  have probEq : (siteLaw half).real G = Clock.weight (Clock.diskExit (ρ*R)) ^ k :=
    (exits_price (mul_pos pos rp).le sides A sp).trans (by rw [card])
  let E := guard S B γ t i ∩ hit A (microRadius e R)
  have sub : E ⊆ G := inter_subset_right.trans (hit_exit deep A)
  change (magnify γ i)^k * (siteLaw half).real E =
    (magnify γ i * Clock.weight (Clock.diskExit (ρ*R)))^k *
      ((siteLaw half).real (E ∩ G)/(siteLaw half).real G)
  rw [inter_eq_self_of_subset_left sub,mul_pow,← probEq,mul_assoc]
  by_cases zero : (siteLaw half).real G = 0
  · have eq := le_antisymm ((measureReal_mono sub).trans_eq zero) measureReal_nonneg
    simp [eq]
  rw [mul_div_cancel₀ _ zero]

#print axioms conditional_eq
#print axioms normalized_limit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
