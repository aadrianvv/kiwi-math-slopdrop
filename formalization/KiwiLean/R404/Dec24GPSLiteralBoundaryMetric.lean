import KiwiLean.R404.Dec24CornerReparam
/-! GPS (2018), Definition 2.1: *exactly* the infimum, over all
corner-preserving domain homeomorphisms, of the supremum distance on
the boundary. We prove that its open sets are precisely the opens used
by the preceding crossing projection. No equivalence with the uniform
distance on the interior is asserted. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Topology GPSQuad
abbrev CornerMap := {h:StdSquare≃ₜStdSquare // ∀ a b,h (corner a b)=corner a b}
instance : Nonempty CornerMap := ⟨⟨Homeomorph.refl _,fun _ _=>rfl⟩⟩
variable {X:Type*} [MetricSpace X]
def errors (F G : BoundaryTest X) (h : CornerMap) : Set ℝ :=
  (fun t=>dist (F.raw.val t) (G.raw.val (h.val t))) '' frame
def gauge (F G : BoundaryTest X) : ℝ := ⨅ h:CornerMap,sSup (errors F G h)

theorem errors_max (F G : BoundaryTest X) (h : CornerMap) : IsGreatest (errors F G h) (sSup (errors F G h)) := by
  apply IsCompact.isGreatest_sSup
  · exact frame_closed.isCompact.image (F.raw.val.continuous.dist (G.raw.val.continuous.comp h.val.continuous))
  · exact Nonempty.image (fun t=>dist (F.raw.val t) (G.raw.val (h.val t))) ⟨corner false false,Or.inl rfl⟩

theorem within_iff_gauge_lt (F G : BoundaryTest X) (r : ℝ) : within F G r ↔ gauge F G < r := by
  have lower : BddBelow (range fun h:CornerMap=>sSup (errors F G h)) := by
    refine ⟨0,fun _ ⟨h,e⟩=>e ▸ ?_⟩
    obtain ⟨w,_,v⟩ := (errors_max F G h).1
    change 0 ≤ sSup (errors F G h)
    rw [←v];exact dist_nonneg
  rw [gauge,ciInf_lt_iff lower]
  constructor
  · rintro ⟨h,lt⟩
    let u : CornerMap := ⟨h.homeo,h.fixes⟩
    obtain ⟨w,mw,e⟩ := (errors_max F G u).1
    exact ⟨u,e ▸ lt w mw⟩
  · rintro ⟨h,hh⟩
    exact ⟨ofCornerFixed h.val h.2,fun z hz => ((errors_max F G h).2 (mem_image_of_mem _ hz)).trans_lt hh⟩

theorem isOpen_iff_GPS_gauge (U : Set (BoundaryTest X)) :
    IsOpen U ↔ ∀ F ∈ U,∃ r>0,∀ G,gauge F G < r → G∈U := by
  change (∀ F ∈ U,∃ r>0,∀ G,within F G r → G∈U) ↔ _
  simp only [within_iff_gauge_lt]
#print axioms within_iff_gauge_lt
#print axioms isOpen_iff_GPS_gauge
end KiwiLean.R404.GPSBoundary
