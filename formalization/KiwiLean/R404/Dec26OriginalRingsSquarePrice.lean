import KiwiLean.R404.Dec26OriginalRingsColorMirror
import KiwiLean.R404.Dec26RectangleExact

/-! A genuine non-independent conditional read of the original ring
with no scaling-limit input: a diagonal-centred axial square may
overlap any of the true unpainted rings. At each finite mesh its
original horizontal crossing has exactly half of their mass. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory RimRead KiwiLean.R398.Arm Drive.BankDual
open scoped Classical

private def dualEquiv:Config ≃ᵐ Config where
  toFun := dualMirror
  invFun := dualMirror
  left_inv := dualMirror_twice
  right_inv := dualMirror_twice
  measurable_toFun := dualMirror_preserves.measurable
  measurable_invFun := dualMirror_preserves.measurable

theorem dualMirror_all_masses (B:Set Config):
    (siteLaw critical).real (dualMirror ⁻¹' B)=(siteLaw critical).real B:=
  congrArg ENNReal.toReal (dualMirror_preserves.measure_preimage_emb dualEquiv.measurableEmbedding B)

theorem mirrored_partition_half (G E:Set Config)(hg:dualMirror ⁻¹' G=G)(he:dualMirror ⁻¹' E=Eᶜ)
    (me:MeasurableSet E):2*(siteLaw critical).real (G∩E)=(siteLaw critical).real G:=by
  have mapping:dualMirror ⁻¹' (G∩E)=G\E:=by rw [preimage_inter,hg,he]; rfl
  have pr:=dualMirror_preserves.measure_preimage_emb dualEquiv.measurableEmbedding (G∩E)
  have eql:=congrArg ENNReal.toReal pr
  change (siteLaw critical).real (dualMirror ⁻¹' (G∩E))=(siteLaw critical).real (G∩E) at eql
  rw [mapping] at eql
  linarith only [eql,measureReal_inter_add_sdiff (μ:=siteLaw critical) (s:=G) me]

private theorem rotate_crossing (a b:ℤ)(U:Set Site):
    across ((mirrorSite ⁻¹' U)∩latticeAxisRectangle a b a b) {z|z.1=a} {z|z.1=b} ↔
      across (U∩latticeAxisRectangle a b a b) {z|z.2=a} {z|z.2=b}:=by
  constructor <;> rintro ⟨l,hl,r,hr,W⟩ <;> refine ⟨mirrorSite l,hl,mirrorSite r,hr,
    W.orient_of_mapsTo true false ?_⟩ <;>
    exact fun _ h=>⟨h.1,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩

private theorem west_east_expansion (u:Config)(a:ℤ)(w:ℕ):
    u∈horizontalRect a a w w ↔
      across (openSites u∩latticeAxisRectangle a (a+w) a (a+w)) {z|z.1=a} {z|z.1=a+w}:=by
  have rect:axisRectangle a a w w=latticeAxisRectangle a (a+w) a (a+w):=by
    ext z;change ((_∧_)∧(_∧_))↔_∧_∧_∧_;tauto
  constructor
  · rintro ⟨l,r,hl,hr,path⟩
    exact ⟨l,hl,r,hr,rect ▸ path⟩
  rintro ⟨l,hl,r,hr,path⟩
  exact ⟨l,r,hl,hr,rect.symm ▸ path⟩

theorem genuine_square_dual (a:ℤ){w:ℕ}(wp:0<w):
    dualMirror ⁻¹' horizontalRect a a w w=(horizontalRect a a w w)ᶜ:=by
  ext u
  change dualMirror u∈horizontalRect a a w w ↔ ¬u∈horizontalRect a a w w
  rw [west_east_expansion,west_east_expansion]
  have colors:openSites (dualMirror u)=mirrorSite ⁻¹' (openSites u)ᶜ:=by
    ext x;change (!u (mirrorSite x))=true ↔ ¬u (mirrorSite x)=true
    cases u (mirrorSite x) <;> decide
  rw [colors,rotate_crossing]
  exact (rectangle_duality a (a+w) a (a+w) (by omega) (by omega) (openSites u)).symm

theorem original_ring_square_exact (R:ℝ)(s:ℕ)(A:Finset Site)(symmetric:∀i∈A,mirrorSite i∈A)
    (a:ℤ){w:ℕ}(wp:0<w):
    2*(siteLaw critical).real (genuineDiskRings R s A∩horizontalRect a a w w)=
      (siteLaw critical).real (genuineDiskRings R s A):=
  mirrored_partition_half _ _ (genuine_ring_mirrored symmetric ..) (genuine_square_dual a wp)
    ((local_horizontalRect a a w w).measurableSet (axisRectangle_finite ..))

theorem conditional_original_ring_square {ρ η:ℝ}(ip:0<η)(thin:2*η<ρ)(k:ℕ):
    ∀ᶠ N:ℝ in Filter.atTop,∀A:Finset Site,A.card≤k→
     (∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*N⌋₊+1≤latticeDist i j)→(∀i∈A,mirrorSite i∈A)→
     ∀a:ℤ,∀w:ℕ,0<w→
      let G:=genuineDiskRings (ρ*N) ⌊η*N⌋₊ A
      (siteLaw critical).real (G∩horizontalRect a a w w)/(siteLaw critical).real G=1/2:=by
  obtain ⟨c,cp,floor⟩:=separated_actual_rings_floor ip thin k
  filter_upwards [floor] with N pay
  intro A small far sym a w wp
  have pos:=cp.trans_le (pay A small far)
  apply (div_eq_iff pos.ne').mpr
  linarith only [original_ring_square_exact (ρ*N) ⌊η*N⌋₊ A sym a wp]

#print axioms original_ring_square_exact
#print axioms conditional_original_ring_square
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
