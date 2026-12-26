import KiwiLean.R404.RingRoughLatchBuffer

/-! If an old terminal fails to have a macroscopic gap from an
active gate, the corresponding child bit is eventually empty or is
true with probability tending to one exponentially in the gate radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch) {v : Quadrant} {m : ℕ} {B : ℝ} {i : L.Label m}

theorem old_gate (frames : ∀ᶠ n in atTop, L.frame v B m n) (mp : 0 < m)
    (clr : Clear R v m) (act : L.Active v m i) (s : Bool) {d : Tile} (hd : d ∈ R.stack)
    {G : ℕ → ℝ → Config} (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical)) :
    Remote d (L.patch v m i) ∨ Reads G (R.query v s d (L.patch v m i)) := by
  obtain ⟨P,Q,ok⟩ := L.occupied frames clr act s hd
  obtain ⟨e,ep,g⟩ := large_radius mp
  have sm := L.patch_small frames
  by_cases a : P
  case neg =>
    left
    refine ⟨e,ep,?_⟩
    filter_upwards [ok,g,sm] with n test low wide x hx y hy
    rw [patch,Rect.box_sites] at hy
    have distant : buffer m n < latticeDist (L.point v m n i) x :=
      lt_of_not_ge fun near => a ((test x near).1.mp hx)
    have tri := latticeDist_triangle (L.point v m n i) y x
    rw [latticeDist_comm y x] at tri
    have near : latticeDist (L.point v m n i) y ≤ railRadius m n := hy
    exact low.trans (by exact_mod_cast (show railRadius m n ≤ latticeDist x y by omega))
  right
  by_cases b : Q
  case neg =>
    apply eventCauchy_congr _ (eventCauchy_empty uniform)
    filter_upwards [ok,sm] with n test wide
    apply eq_empty_iff_forall_notMem.mpr
    rintro u ⟨_,_,y,hy,walk⟩
    rw [patch,Rect.box_sites] at hy
    have near : latticeDist (L.point v m n i) y ≤ railRadius m n := hy
    exact b ((test y (near.trans (by omega))).2.mp walk.target_mem.1)
  apply eventCauchy_of_read_limit uniform _ univ
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have tiny := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const pos
  obtain ⟨M,price⟩ := eventually_atTop.mp tiny
  filter_upwards [ok,g,sm,(mesh_big.const_mul_atTop ep).eventually
    (eventually_ge_atTop (M:ℝ))] with n test low wide big
  have many : Abundant (piece R.w R.c (mask v s) n ∩ (d n).sites ∩ (L.patch v m i n).sites) M := by
    have size : M ≤ railRadius m n := by exact_mod_cast big.trans low
    let c := L.point v m n i
    apply long_piece c.1 c.2
    intro t
    let z : Site := (c.1,c.2+t.val)
    have near : latticeDist c z ≤ railRadius m n := by
      simp only [z,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub];omega
    have h := test z (near.trans (by omega))
    exact ⟨⟨h.2.mpr b,h.1.mpr a⟩,by rw [patch,Rect.box_sites];exact near⟩
  obtain ⟨F,card,sub⟩ := many
  have eq (S : Set Config) : errors (G n ⁻¹' S) univ = G n ⁻¹' Sᶜ := by
    ext; simp [errors]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,eq,
    (law n).measureReal_preimage (R.query_measurable ..).compl.nullMeasurableSet]
  simp only [query,crossPiece,sameColour_sites]
  exact (overlapping_banks (p:=critical) rfl (piece R.w R.c (mask v s) n)
    (d n).sites (L.patch v m i n).sites R.b F fun x hx =>
      ⟨(sub x hx).1.1,(sub x hx).1.2,(sub x hx).2⟩).trans_lt (price _ card)

#print axioms old_gate
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
