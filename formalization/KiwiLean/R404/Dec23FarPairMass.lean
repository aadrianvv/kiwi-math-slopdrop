import KiwiLean.R404.Dec23CleanRootPair
/-! Read a single true moving cluster mass using only pair bits for
well-separated macroscopic terminals. The deleted local mass consists of
actual connected lattice pairs, never of unobserved signed area. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem occupationError_mono {I W:Finset Site}(sub:I⊆W)(p:Icc (0:ℝ) 1)(r:ℝ)(s t:ℕ)(v:ArmLabels):
    occupationError I p r s t v≤occupationError W p r s t v:=by
  have monotone (B:Site→Set ArmLabels):
      (∑z∈I,(B z).indicator (fun _=>(1:ℝ)) v)≤∑z∈W,(B z).indicator (fun _=>(1:ℝ)) v:=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _
  exact add_le_add (add_le_add (monotone _) (monotone _)) (monotone _)

def farPairSignature (U A:Set Site)(Q:ι→Set Site)(far:Finset ι):Finset ι:=
  far.filter fun i=>terminalPair U A (Q i)

theorem counted_anchor_pair_mass (W:Finset Site)(idx:Site→ι)(Q:ι→Set Site)(G:Site→Prop)(far:Finset ι)
    {frame:Set Site}{p:Icc (0:ℝ) 1}{v:ArmLabels}{z:Site}{s t:ℕ}{r:ℝ}
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (buf:∀y∈W,cellBuffer frame y r)(self:∀y∈W,y∈Q (idx y))
    (small:∀y∈W,Q (idx y)⊆boxAround y (s-1))
    (gate:∀y∈W,(v∈siteArmFlag critical r y→G y) ∧ (G y→v∈siteArmFlag critical (r/2) y))
    (zw:z∈W)(clean:cleanArmSite p r s t v z)(seen:G z)
    (large:pieceSpans (thresholdBoard frame p v) z (2*r))
    (sep:∀j∈far,∀a∈Q (idx z),∀b∈Q j,2*r≤dist (equilateral a) (equilateral b)):
    let U:=thresholdBoard frame p v
    |((W.filter (fun y=>y∈sitePiece U z)).card:ℝ)-
        cellSignatureMass W idx G (farPairSignature U (Q (idx z)) Q far)|≤
      occupationError W p r s t v+((W.filter (fun y=>idx y∉far ∧ y∈sitePiece U z)).card:ℝ):=by
  intro U
  let J:=W.filter fun y=>idx y∈far
  have sub:J⊆W:=Finset.filter_subset _ _
  have equivalent (j:ι)(hj:j∈far):
      terminalPair U (Q (idx z)) (Q j) ↔ j∈terminalSignature U Q z:=by
    rw [mem_terminalSignature]
    have base:=@clean_root_pair_iff frame (Q (idx z)) (Q j) p v z s t r sp st room (buf z zw) (G z)
      (gate z zw) clean (self z zw) (small z zw) (sep j hj)
    exact ⟨fun h=>base.mp ⟨seen,h⟩,fun h=>(base.mpr h).2⟩
  have equal:cellSignatureMass W idx G (farPairSignature U (Q (idx z)) Q far)=
      cellSignatureMass J idx G (terminalSignature U Q z):=by
    rw [cellSignatureMass_eq_count,cellSignatureMass_eq_count]
    congr 2
    ext y
    simp only [Finset.mem_filter,farPairSignature,J]
    constructor
    · rintro ⟨yw,⟨yf,H⟩,gy⟩
      exact ⟨⟨yw,yf⟩,(equivalent _ yf).mp H,gy⟩
    · rintro ⟨⟨yw,yf⟩,H,gy⟩
      exact ⟨yw,⟨yf,(equivalent _ yf).mpr H⟩,gy⟩
  have count:(W.filter (fun y=>y∈sitePiece U z)).card=
      (J.filter (fun y=>y∈sitePiece U z)).card+(W.filter (fun y=>idx y∉far ∧ y∈sitePiece U z)).card:=by
    let V:=W.filter (fun y=>y∈sitePiece U z)
    have h:=Finset.card_filter_add_card_filter_not (s:=V) (fun y=>idx y∈far)
    simpa only [V,J,Finset.filter_filter,and_comm] using h.symm
  have price:=signed_mesh_component_count J idx Q G sp st room (fun y hy=>buf y (sub hy))
    large (fun y hy=>self y (sub hy)) (fun y hy=>small y (sub hy)) (fun y hy=>gate y (sub hy))
  change |((J.filter (fun y=>y∈sitePiece U z)).card:ℝ)-_|≤occupationError J p r s t v at price
  rw [equal,count,Nat.cast_add,add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add (price.trans (occupationError_mono sub p r s t v))
    (le_of_eq (abs_of_nonneg (Nat.cast_nonneg _))))

#print axioms counted_anchor_pair_mass
end KiwiLean.R404.Triangular.RecordCross
end
