import KiwiLean.R404.MixFreeBits

/-! # Translation and replacement of a single conditioned disk -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {E F : Set Config} {S V : Set Site} {R ε : ℝ} {s r : ℕ}
variable {i : Site} {L : ℕ}

def annulusAt (R : ℝ) (s : ℕ) (i : Site) := shiftConfig i ⁻¹' annulus R s

theorem annulusAt_reads (rp : 0 ≤ R) (size : 2*(R+2) ≤ L) (s : ℕ) (i : Site) :
    ReadsColors (boxAround i L \ {i}) (annulusAt R s i) := by
  intro w v eq
  apply annulus_reads rp s
  intro x hx
  have sm : euclideanRadius x < R+2 := hx.1
  have low : (latticeDist 0 x : ℝ) ≤ L := by
    linarith only [PivotalAngle.box_metric x,sm,size]
  have no : x ≠ 0 := by
    intro e
    exact hx.2 (by rw [e];simp [boxAround,latticeDist_self])
  apply eq (x:=i+x)
  refine ⟨?_,fun h => no (add_eq_left.mp h)⟩
  change latticeDist i (i+x) ≤ L
  rw [origin_dist_moved]
  exact_mod_cast low

theorem moved_probe (rp : 0 ≤ R) (s : ℕ) (i : Site) (em : MeasurableSet E) :
    probe (annulusAt R s i) E = diskLaw R s (shiftConfig (-i) ⁻¹' E) := by
  have ms := (annulus_remote rp s).meas
  have mp := measurePreserving_shiftConfig half i
  have mn := measurePreserving_shiftConfig half (-i)
  have both := mp.measureReal_preimage (ms.inter (mn.measurable em)).nullMeasurableSet
  have eq : shiftConfig i ⁻¹' (shiftConfig (-i) ⁻¹' E) = E := by
    ext w
    have same : shiftConfig (-i) (shiftConfig i w) = w := by
      ext z;simp [shiftConfig]
    simp only [mem_preimage,same]
  rw [preimage_inter,eq] at both
  unfold probe annulusAt mass diskLaw
  rw [both,mp.measureReal_preimage ms.nullMeasurableSet]
  rfl

theorem moved_remote (sf : S.Finite) (read : ReadsColors S E)
    (out : ∀ x ∈ S, r < latticeDist i x) : Remote r (shiftConfig (-i) ⁻¹' E) := by
  refine ⟨_,sf.image (fun z => -i+z),?_,?_⟩
  · intro w v eq
    exact read (fun {_} hx => eq (mem_image_of_mem _ hx))
  rintro _ ⟨x,hx,rfl⟩
  have h := out x hx
  simpa only [latticeDist,sub_zero,sub_eq_neg_add,neg_zero,zero_add] using h

theorem replace_one (rp : 0 ≤ R) (size : 2*(R+2) ≤ L)
    (sf : S.Finite) (vf : V.Finite) (e : ReadsColors S E) (f : ReadsColors V F)
    (outside : ∀ x ∈ S, x = i ∨ r < latticeDist i x)
    (dis : Disjoint (boxAround i L) V)
    (cmp : ∀ {G : Set Config}, Remote r G → |diskLaw R 0 G - diskLaw R s G| < ε)
    (fp : 0 < mass F) :
    |probe (annulusAt R 0 i ∩ F) E - probe (annulusAt R s i ∩ F) E| ≤ ε := by
  let U := boxAround i L \ {i}
  let W := insert i V
  have uf : U.Finite := (finite_boxAround ..).subset sdiff_subset
  have wf : W.Finite := vf.insert _
  have g : ReadsColors W F := fun {_ _} h => f (h.mono (subset_insert ..))
  have off : Disjoint U W := by
    apply disjoint_left.mpr
    rintro x hx (eq|h)
    · exact hx.2 eq
    exact disjoint_left.mp dis hx.1 h
  have rd (a) : ReadsColors U (annulusAt R a i) := annulusAt_reads rp size _ _
  have out : ∀ x ∈ S \ W, r < latticeDist i x := fun _ h =>
    (outside _ h.1).resolve_left (fun eq => h.2 (Or.inl eq))
  have test {G : Set Config} (far : ∃ T : Set Site, T.Finite ∧ ReadsColors T G ∧ ∀ x ∈ T, r < latticeDist i x) :
      |probe (annulusAt R 0 i) G - probe (annulusAt R s i) G| < ε := by
    obtain ⟨T,fin,k,away⟩ := far
    rw [moved_probe rp _ _ (k.measurableSet fin),moved_probe rp _ _ (k.measurableSet fin)]
    exact cmp (moved_remote fin k away)
  have dist := weighted uf wf sf (rd 0) (rd s) e g off out @test
  have unfold' (a) : probe (annulusAt R a i ∩ F) E = probe (annulusAt R a i) (E ∩ F) / mass F := by
    rw [probe,probe,independent uf wf off (rd a) g,inter_assoc,inter_comm F E,div_div]
  rw [unfold',unfold',← sub_div,abs_div,abs_of_pos fp,div_le_iff₀ fp,mul_comm ε]
  exact dist

#print axioms replace_one
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
