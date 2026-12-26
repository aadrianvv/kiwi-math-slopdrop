import KiwiLean.R404.Dec26RecenterGeometry
import KiwiLean.R398.ArmRadius

/-! All integer dilations of a strictly interior lattice observer have
a genuine diverging conformal radius after recentering. There is a whole
untranslated n-box inside the shifted board; no conformal derivative
asymptotic or regularity of moving Riemann maps is needed. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter

open Set Metric Filter KiwiLean.R398.Arm
open scoped Topology
noncomputable section

def integerBox (n : ℕ) := {x : Site | |x.1|≤n ∧ |x.2|≤n}

theorem contains_box {k n : ℕ} (kp : 0<k) {x : Site} (h : x ∈ integerBox (k-1)) :
    integerBox n ⊆ moved (n • x) (integerBox (k*n)) := by
  intro y hy
  have bound {p q : ℤ} (u : |p| ≤ (↑(k-1):ℤ)) (v : |q|≤(n:ℤ)) :
      |(n:ℤ)*p+q| ≤ (↑(k*n):ℤ) := by
    calc
      |(n:ℤ)*p+q| ≤ |(n:ℤ)*p|+|q| := abs_add_le _ _
      _ ≤ (n:ℤ)*(↑(k-1):ℤ)+(n:ℤ) := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℤ))]
        exact add_le_add (mul_le_mul_of_nonneg_left u (by positivity)) v
      _ = _ := by
        rw [Nat.cast_sub (show 1≤k from kp),Nat.cast_mul,Nat.cast_one]
        ring
  change |(n • x.1 : ℤ) + y.1| ≤ _ ∧ |(n • x.2 : ℤ) + y.2| ≤ _
  simpa only [nsmul_eq_mul] using
    And.intro (bound h.1 hy.1) (bound h.2 hy.2)

private theorem reg_mono {A B : Set Site} (sub : A ⊆ B) : tileRegion A ⊆ tileRegion B :=
  interior_mono (iUnion₂_mono' fun s hs => ⟨s,sub hs,Subset.rfl⟩)

private theorem box_finite (n : ℕ) : (integerBox n).Finite := by
  let f := Set.finite_Icc (-(n:ℤ)) (n:ℤ)
  exact (f.prod f).subset fun x hx => ⟨abs_le.mp hx.1,abs_le.mp hx.2⟩

private theorem finite_radius_bound {S : Set Site} (fin : S.Finite) :
    ∃ r : ℝ, tileRegion S ⊆ closedBall (0:ℂ) r := by
  obtain ⟨r,h⟩ := (fin.image euclideanRadius).bddAbove
  exact ⟨r+1,(reg_mono (B:=disk r) (fun s hs => h (mem_image_of_mem _ hs))).trans (disk_outer r)⟩

theorem observer_radius_big {k : ℕ} (kp : 0<k) {x : Site} (h : x ∈ integerBox (k-1))
    (big : Tendsto (fun n => radius (integerBox n)) atTop atTop)
    (zero : ∀ n : ℕ, (0:ℂ)∈tileRegion (integerBox n)) :
    Tendsto (fun n : ℕ => radius (moved (n•x) (integerBox (k*n)))) atTop atTop := by
  apply tendsto_atTop_mono _ big
  intro n
  have fin : (moved (n•x) (integerBox (k*n))).Finite :=
    (box_finite _).preimage (add_right_injective _).injOn
  obtain ⟨r,out⟩ := finite_radius_bound fin
  exact crad_mono (zero _) (reg_mono (contains_box kp h)) out

#print axioms contains_box
#print axioms observer_radius_big
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
