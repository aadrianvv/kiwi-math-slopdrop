import KiwiLean.R404.RingBoundedGPS
/-! Genuine finite-volume experiment: color only those lattice sites whose
centres are inside the room. Any test carried by the inner third gives
literally the full-plane read, for all meshes, not only in distribution. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Set MeasureTheory GPSMarks GPSPlane GPSBoundary GPSQuad
open scoped ENNReal Topology Classical
def clip (m n:ℕ)(w:Config)(s:Site):Bool:=
 if GPSPlane.scaled (n+1:ℕ) s∈Metric.ball 0 (m:ℝ) then w s else false
theorem clip_continuous (m n:ℕ):Continuous (clip m n):=by
 apply continuous_pi
 intro s
 by_cases h:GPSPlane.scaled (n+1:ℕ) s∈Metric.ball 0 (m:ℝ)
 · simpa only [clip,ite_eq_left h] using (continuous_apply s:Continuous (fun w:Config=>w s))
 · simpa only [clip,ite_eq_right h] using (continuous_const:Continuous (fun _:Config=>false))
def recorded (m n:ℕ)(w:Config):Room m:=(toRoom m) (roomRead m n (clip m n w))
theorem recorded_meas (m n:ℕ):Measurable (recorded m n):=
 ((toRoom m).continuous.comp ((roomRead_continuous m n).comp (clip_continuous m n))).measurable
def croppedLaw (q:ℕ→Bias)(m n:ℕ):ProbabilityMeasure (Room m):=
 ProbabilityMeasure.map (⟨siteLaw (q n),inferInstance⟩:ProbabilityMeasure Config) (recorded m n)
theorem center_in_room {m n:ℕ}{x:GPSPlane.Plane}{z:Site}(h:x∈Metric.ball 0 ((m:ℝ)/3))
    (near:x∈tile (n+1:ℕ) z):GPSPlane.scaled (n+1:ℕ) z∈Metric.ball 0 (m:ℝ):=by
 have zero:GPSPlane.scaled (n+1:ℕ) 0=0:=by
   have e:equilateral 0=0:=norm_eq_zero.mp euclideanRadius_zero
   simp [GPSPlane.scaled,e]
 have close:=near (0:Site)
 change dist x (GPSPlane.scaled (n+1:ℕ) z)≤dist x (GPSPlane.scaled (n+1:ℕ) 0) at close
 rw [zero] at close
 have bound:=dist_triangle (GPSPlane.scaled (n+1:ℕ) z) x 0
 rw [dist_comm (GPSPlane.scaled (n+1:ℕ) z) x] at bound
 exact Metric.mem_ball.mpr (by linarith only [bound,close,Metric.mem_ball.mp h])
theorem inner_test_matches {m n:ℕ} (q:Quad GPSPlane.Plane)
    (ins:range (embeddedTest q).val ⊆ Metric.ball 0 ((m:ℝ)/3)) (w:Config):
    let full:range (embeddedTest q).val ⊆ Metric.ball 0 (m:ℝ):=
      ins.trans (Metric.ball_subset_ball (by have:=Nat.cast_nonneg (α:=ℝ) m; linarith))
    recorded m n w∈bit (⟨fromChart q,full⟩:DTest m) ↔
      q∈(GPSPlane.encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n) w).crossed:=by
 dsimp only
 refine (bit_matches_chart _ _ _).trans ?_
 apply (embeddedCrossed_chart _ _).symm.trans
 apply Iff.trans (embedded_tile_reads (embeddedTest q) (u:=clip m n w) (v:=w) ?_)
 · exact embeddedCrossed_chart _ _
 · rintro z ⟨x,xt,near⟩
   exact ite_eq_left (center_in_room (ins xt) near)
#print axioms inner_test_matches
end KiwiLean.R404.Triangular.GPSRoom
