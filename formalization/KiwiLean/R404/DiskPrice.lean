import KiwiLean.R404.DiskCorner
import KiwiLean.R404.MixAnnularScale

/-! # Uniform lower bound on short conditioning annuli

At fixed positive radii, all the separations in the product test
leave the annular normalizer uniformly away from zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
open Real

theorem product {R : ℝ} (rp : 0 ≤ R) {L : ℕ} (size : 2*(R+2) ≤ L)
    (s : ℕ) (A : Finset Site) (sep : Spaced A (2*L+1)) :
    mass (holes R s A) = mass (annulus R s) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [holes,mass]
  | @insert i A hi ih =>
    have prev : Spaced A (2*L+1) := fun j hj k hk => sep j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk)
    have off : Disjoint (boxAround i L) (disks L A) := by
      apply disjoint_left.mpr
      intro p hp hx
      obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp hx
      have ne : i ≠ j := by rintro rfl;contradiction
      have far := sep i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) ne
      have tri := latticeDist_triangle i p j
      rw [latticeDist_comm p j] at tri
      have a : latticeDist i p ≤ L := hp
      have c : latticeDist j p ≤ L := b
      omega
    have eq : holes R s (insert i A) = annulusAt R s i ∩ holes R s A := by ext;simp [holes]
    have fin : (disks L A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
    have localA : ReadsColors (disks L A) (holes R s A) := by
      rw [← marked_full]
      exact marked_reads rp size _ _ _
    have localI : ReadsColors (boxAround i L) (annulusAt R s i) :=
      fun {_ _} h => annulusAt_reads rp size _ _ (h.mono sdiff_subset)
    have price : mass (annulusAt R s i) = mass (annulus R s) :=
      (measurePreserving_shiftConfig half i).measureReal_preimage
        (annulus_remote rp s).meas.nullMeasurableSet
    rw [eq,independent (finite_boxAround ..) fin off localI localA,price,ih prev,
      Finset.card_insert_of_notMem hi,pow_succ,mul_comm]

theorem lower {d ρ η : ℝ} (dp : 0 < d)
    (price : PowerOrder (fun R => Clock.weight (diskExit R)) d)
    (pos : 0 < ρ) (en : 0 < η) (tiny : η < ρ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ N : ℝ in atTop,
      c ≤ mass (annulus (ρ*N) ⌊η*N⌋₊) := by
  obtain ⟨K,L,rate⟩ := rates dp price
  have kp := zero_lt_one.trans_le rate.k1
  refine ⟨min 1 ((η/(3*ρ))^(5/4:ℝ)/K),by positivity,min_le_left ..,?_⟩
  have lim : Tendsto (fun N : ℝ => ρ*N) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos pos).mpr tendsto_id
  filter_upwards [lim.eventually (eventually_ge_atTop (L+1:ℝ)),eventually_gt_atTop (0:ℝ)]
    with N far np
  let t := ⌈2*(ρ*N)⌉₊
  let s := ⌊η*N⌋₊
  have high : 2*(ρ*N) ≤ t := Nat.le_ceil _
  have small : (t:ℝ) < 2*(ρ*N)+1 := Nat.ceil_lt_add_one (by positivity)
  have st : s < t := Nat.cast_lt (α:=ℝ) |>.mp (by
    linarith only [high,Nat.floor_le (mul_pos en np).le,mul_lt_mul_of_pos_right tiny np,far])
  have lt : L ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  have sub : frozen 0 s t ⊆ annulus (ρ*N) s := by
    rintro u ⟨w,ok,hit⟩
    refine ⟨w,fun z hz => ?_,disk_landed high w ((frozen_center ..).mpr hit)⟩
    exact by_contra fun ne => Bool.false_ne_true (ok z hz (Ne.symm ne))
  apply (min_le_right ..).trans
  apply le_trans _ (show Bridge.charge s t ≤ mass (annulus (ρ*N) s) from measureReal_mono sub)
  rw [div_le_iff₀ kp,mul_comm _ K]
  apply le_trans _ (rate.lower lt st)
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  rw [show η/(3*ρ) = η*N/(3*ρ*N) by field_simp]
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  exact div_le_div₀ (by positivity) (Nat.lt_floor_add_one (η*N)).le tp (by linarith)

#print axioms product
#print axioms lower
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
