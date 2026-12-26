import KiwiLean.R398.MacroscopicDisk
import KiwiLean.R398.HalfRingBoxArm

/-! A wired approach to the origin forces an ordinary arm across
a square annulus. Consequently the remaining component retains a
fixed fraction of the starting radius outside an arbitrarily small
event, uniformly over all large domains. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm
open Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

theorem reach_arm {U : Set Site} (dom : Domain U) {L : ℝ} {a b : ℕ}
    (inner : 2*L ≤ a) (ab : a ≤ b) (room : 1024*(2*(b:ℝ)+1) < radius U) :
    reach U L ⊆ BoxArm 0 a b := by
  have far {x : Site} (out : x ∉ U) : 2*(b:ℝ)+1 < euclideanRadius x := by
    have e := radius_le_exterior_center dom out
    have p : 0 ≤ euclideanRadius x := by rw [← center_norm];exact norm_nonneg _
    linarith only [e,room,mul_le_mul_of_nonneg_right Real.pi_le_four p]
  have low {x : Site} (mem : x ∈ boxAround 0 b) : euclideanRadius x ≤ 2*(b:ℝ) := by
    have le : (siteRadius x:ℝ) ≤ b := by exact_mod_cast mem_boxAround_zero.mp mem
    exact (euclideanRadius_le_lattice x).trans (by linarith)
  rintro ω ⟨x,⟨y,out,path⟩,le⟩
  have rad : siteRadius x ≤ a := by
    exact_mod_cast (show (siteRadius x:ℝ) ≤ a by linarith [latticeRadius_le_twice_euclidean x])
  have inside : x ∈ U := by
    by_contra no
    linarith only [far no,low (mem_boxAround_zero.mpr (rad.trans ab))]
  obtain ⟨z,_,walk,u,hu,edge⟩ := walk_to_exit inside (walk_reverse path) out
  refine ⟨x,mem_boxAround_zero.mpr rad,z,?_,walk.mono ?_⟩
  · intro mem
    linarith only [far hu,low mem,adjacent_euclideanRadius_le edge]
  exact fun _ h => h.1.resolve_right (fun k => k h.2)

theorem core_radius_tail {η : ℝ} (p : 0 < η) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ U : Set Site, Domain U → R ≤ radius U →
      ∃ E : Set Config, MeasurableSet E ∧ (crit).real E ≤ η ∧
        ∀ ω ∉ E, c * radius U ≤ radius (core U ω) := by
  obtain ⟨k,kp,bound⟩ := critical_boxArm_small η p
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  refine ⟨1/(20000*k),200000*k,by positivity,by positivity,?_⟩
  intro U dom big
  let L := radius U / (10000*k)
  have size : 20 ≤ L := (le_div_iff₀ (by positivity : 0 < (10000:ℝ)*k)).mpr (by linarith)
  have eq : L*(10000*k) = radius U := div_mul_cancel₀ _ (by positivity)
  let a := ⌈2*L⌉₊
  have lo : 2*L ≤ a := Nat.le_ceil _
  have hi : (a:ℝ) < 2*L+1 := Nat.ceil_lt_add_one (by linarith)
  have large : 20 ≤ a := by exact_mod_cast (show (20:ℝ) ≤ a by linarith)
  have fits : 1024*(2*((k*a:ℕ):ℝ)+1) < radius U := by
    push_cast
    linarith only [eq,k1,mul_le_mul_of_nonneg_right size (zero_le_one.trans k1),
      mul_le_mul_of_nonneg_left hi.le (zero_le_one.trans k1)]
  refine ⟨_,boxArm_measurable 0 a (k*a),bound 0 a (k*a) large le_rfl,?_⟩
  intro ω safe
  have far : ω ∉ reach U L := fun mem => safe (reach_arm dom lo (Nat.le_mul_of_pos_left a kp) fits mem)
  have retained := retained_radius (by linarith : 2 < L) dom.1 far
  rw [← eq]
  field_simp
  linarith only [retained,size]

#print axioms core_radius_tail

end
end KiwiLean.R404.Triangular.Drive
