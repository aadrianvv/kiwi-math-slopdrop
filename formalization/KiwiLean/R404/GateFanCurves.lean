import KiwiLean.R404.GateMeshCurves
import KiwiLean.R404.GateAlternation
import KiwiLean.R404.GateRimMetric
import KiwiLean.R404.GatePorts

/-! Interpolate four ordered contacts on the inner square to the four
coordinate directions on the doubled square. Both the straight gaps
and the gap across the cut of the rim parameter survive interpolation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Clock
open scoped Classical

structure ContactData (R m : ℕ) where
  key : Fin 4 → ℤ
  colour : Bool
  rp : 2 ≤ R
  mr : m ≤ R
  bounds : ∀ i, 0 ≤ key i ∧ key i < 8*(R:ℤ)
  gap : ∀ i j, i < j → key i + 2*(m:ℤ) ≤ key j ∧ key j + 2*(m:ℤ) ≤ key i + 8*(R:ℤ)

variable {R m h : ℕ}

namespace ContactData
variable (A : ContactData R m)

def angle (i : Fin 4) (r : ℕ) : ℤ :=
  if r ≤ 2*R then lerp R (A.key i) (port A.colour i (2*(R:ℤ))) ((r:ℤ)-R)
  else port A.colour i r

def point (i : Fin 4) (r : ℕ) : Site := rimAt r (A.angle i r)

theorem angle_far (i : Fin 4) {r : ℕ} (big : 2*R ≤ r) :
    A.angle i r = port A.colour i r := by
  unfold angle
  split
  · have rp := A.rp
    rw [show (r:ℤ)-R = R by omega, (lerp_ends (by omega : 0 < (R:ℤ)) _ _).2]
    rw [show (r:ℤ) = 2*R by omega]
  rfl

theorem point_start (i : Fin 4) : A.point i R = rimAt R (A.key i) := by
  have rp := A.rp
  unfold point angle
  rw [ite_eq_left (show R ≤ 2*R by omega),sub_self,(lerp_ends (by omega : 0 < (R:ℤ)) _ _).1]

theorem angle_range (i : Fin 4) {r : ℕ} (side : R ≤ r) :
    0 ≤ A.angle i r ∧ A.angle i r ≤ 10*(r:ℤ) := by
  rcases le_total r (2*R) with small|large
  · have rp := A.rp
    obtain ⟨p,q⟩ := port_range A.colour i (r:=2*(R:ℤ)) (by omega)
    rw [angle,ite_eq_left small]
    have H := lerp_inside (by omega : 0 < (R:ℤ)) (by omega : 0 ≤ (r:ℤ)-R) (by omega)
      (A.bounds i).1 (A.bounds i).2.le p (by omega)
    omega
  rw [A.angle_far i large]
  have := port_range A.colour i (Int.natCast_nonneg r)
  omega

theorem point_radius (i : Fin 4) {r : ℕ} (side : R ≤ r) : latticeDist 0 (A.point i r) = r :=
  Int.ofNat_inj.mp (rimAt_dist (A.angle_range i side).1 (A.angle_range i side).2)

private theorem inner_speed (i : Fin 4) {r q : ℕ} (_side : R ≤ r) (le : r ≤ q) (small : q ≤ 2*R) :
    latticeDist (A.point i r) (A.point i q) ≤ 27*(q-r) := by
  have rp := A.rp
  have k := A.bounds i
  have p := port_range A.colour i (r:=2*(R:ℤ)) (by omega)
  have pay := lerp_lip (a:=A.key i) (b:=port A.colour i (2*(R:ℤ))) (by omega : 0 < (R:ℤ))
    (by omega : (r:ℤ)-R ≤ (q:ℤ)-R) (by omega) (by omega)
  unfold point angle
  rw [ite_eq_left (le.trans small),ite_eq_left small]
  have h := rimAt_lip (Int.natCast_nonneg r) (by omega : (r:ℤ) ≤ q)
    (j:=lerp R (A.key i) (port A.colour i (2*(R:ℤ))) ((r:ℤ)-R))
    (k:=lerp R (A.key i) (port A.colour i (2*(R:ℤ))) ((q:ℤ)-R))
    (by omega) (by omega)
  omega

private theorem outer_speed (i : Fin 4) {r q : ℕ} (big : 2*R ≤ r) (le : r ≤ q) :
    latticeDist (A.point i r) (A.point i q) ≤ 27*(q-r) := by
  unfold point
  rw [A.angle_far i big,A.angle_far i (big.trans le)]
  have p := port_range A.colour i (by omega : 0 ≤ (q:ℤ)-r)
  rw [show port A.colour i ((q:ℤ)-r) = port A.colour i q - port A.colour i r by
    unfold port; ring] at p
  have h := rimAt_lip (Int.natCast_nonneg r) (by omega : (r:ℤ) ≤ q)
    (j:=port A.colour i r) (k:=port A.colour i q) (by omega) (by omega)
  omega

theorem point_speed (i : Fin 4) {r q : ℕ} (side : R ≤ r) (le : r ≤ q) :
    latticeDist (A.point i r) (A.point i q) ≤ 27*(q-r) := by
  rcases le_total q (2*R) with small|far
  · exact A.inner_speed i side le small
  rcases le_total (2*R) r with big|near
  · exact A.outer_speed i big le
  have step := latticeDist_triangle (A.point i r) (A.point i (2*R)) (A.point i q)
  have h := A.inner_speed i side near le_rfl
  have k := A.outer_speed i le_rfl far
  omega

private theorem point_gap_lt {i j : Fin 4} (ij : i < j) {r : ℕ} (side : R ≤ r) :
    m ≤ latticeDist (A.point i r) (A.point j r) := by
  apply rimAt_gap (A.angle_range i side).1 (A.angle_range j side).2
  all_goals
    have mr := A.mr
    have rp := A.rp
    rcases le_total r (2*R) with small|large
    · have ends := port_gap A.colour ij (by omega : 0 ≤ 2*(R:ℤ))
      have sep := lerp_gap (by omega : 0 < (R:ℤ)) (by omega : 0 ≤ (r:ℤ)-R) (by omega)
        (b:=port A.colour i (2*(R:ℤ))) (d:=port A.colour j (2*(R:ℤ)))
        (A.gap i j ij).1 (by omega) (A.gap i j ij).2 (by omega)
      unfold angle
      rw [ite_eq_left small]
      omega
    rw [A.angle_far i large,A.angle_far j large]
    have := port_gap A.colour ij (Int.natCast_nonneg r)
    omega

theorem point_gap {i j : Fin 4} (ne : i ≠ j) {r : ℕ} (side : R ≤ r) :
    m ≤ latticeDist (A.point i r) (A.point j r) := by
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact A.point_gap_lt ij side
  rw [latticeDist_comm]
  exact A.point_gap_lt ji side

end ContactData

theorem seed_curves {ω : Config} {b : Bool} {u : Fin 4 → Site} (S : Seed R m h b u ω)
    (rp : 2 ≤ R) (mr : m ≤ R) : Nonempty (Curves R m h b u) := by
  choose x near edge path using S.land
  obtain ⟨σ,ordered,c,alt⟩ := sorted_alternating rp S.A x edge path
  let A : ContactData R m :=
    { key := fun i => rimKey R (x (σ i))
      colour := c
      rp := rp
      mr := mr
      bounds := fun i => rim_bounds rp (edge _)
      gap := fun i j lt => rimKey_gap (edge _) (edge _)
        (S.apart _ _ (σ.injective.ne lt.ne) _ (path _).target_mem.1
          (by rw [edge];omega) _ (path _).target_mem.1) (ordered lt).le }
  refine ⟨⟨fun s t => σ (rank c s t),?_,fun s t => A.point (rank c s t),?_,
    fun _ _ _ side => A.point_radius _ side, fun _ _ _ _ side le => A.point_speed _ side le,
    fun t t' _ side => A.point_gap (rank_ne c t t') side,?_⟩⟩
  · intro s t
    rw [← S.first,alt,rank_colour]
  · intro s t
    rw [A.point_start,rimAt_key (edge _)]
    exact near _
  intro s t r big
  unfold ContactData.point
  rw [A.angle_far _ big]
  exact port_site c s t (Int.natCast_nonneg r)

#print axioms seed_curves
end KiwiLean.R404.Triangular.Nolin.Gates
