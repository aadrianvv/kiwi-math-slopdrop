import KiwiLean.S0003.LexLattice
import KiwiLean.S0003.Resolution

/-! Every nonempty open portion of the cube contains a lattice
point at every sufficiently small pitch. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {d : ℕ}

def toSite (x : Coord d) (c : ℝ) : Label d :=
  toLex fun i => ⌊x i/c⌋

lemma shift_pitch (a : ℝ) : Tendsto (fun c : ℝ => a-c) (𝓝[>] 0) (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).sub
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)

lemma site_limit (x : Coord d) :
    Tendsto (fun c => site c (toSite x c)) (𝓝[>] 0) (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift_pitch (x i)) tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have p : 0 < c := hc
    change x i - c ≤ c * (⌊x i/c⌋ : ℝ)
    have H := (div_lt_iff₀' p).mp (Int.lt_floor_add_one (x i/c))
    linarith
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (le_div_iff₀' (show 0 < c from hc)).mp (Int.floor_le (x i/c))

theorem grid_scans (d : ℕ) (L : ℝ) : Scans (𝓝[>] 0) (fun c => grid d c L) (cube d L) := by
  constructor
  · filter_upwards [self_mem_nhdsWithin] with c p
    rintro _ ⟨i,hi,rfl⟩
    exact site_in_cube p i hi
  intro C o h
  obtain ⟨x,hx⟩ := h
  have E : IsOpen (cube d L ∩ C) := (rectangle_open _ _).inter o
  filter_upwards [(site_limit x) (E.mem_nhds hx),self_mem_nhdsWithin] with c hc p
  exact ⟨_,⟨toSite x c,(mem_labels p).mpr hc.1,rfl⟩,hc.2⟩

lemma grid_mass (d : ℕ) {L : ℝ} (l : 0 < L) :
    Tendsto (fun c => c^d * ((labels d c L).card : ℝ)) (𝓝[>] 0) (𝓝 (L^d)) := by
  have H : Tendsto (fun c : ℝ => c * sideCount c L) (𝓝[>] 0) (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift_pitch L) tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact (sideCount_bounds (L := L) hc).1
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (sideCount_bounds (L := L) hc).2
  refine (H.pow d).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [labels_card d hc l,mul_pow]

end Arrangement
end KiwiLean.S0003
