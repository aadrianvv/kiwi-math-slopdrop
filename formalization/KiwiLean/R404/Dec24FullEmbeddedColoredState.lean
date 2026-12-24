import KiwiLean.R404.Dec24EmbeddedHardGuard
import KiwiLean.R404.Dec23GPSClosedCrossings
/-! The literal Schramm--Smirnov full-square crossing record of any closed
colored subset, with arbitrary embedded squares and compact connected
(not necessarily path-connected) witnesses. Compactness is used in the
fixed parameter square; the ambient plane need not be compact. -/
noncomputable section
namespace KiwiLean.R404.GPSQuad
open Set TopologicalSpace Topology
variable {X : Type*} [TopologicalSpace X]

def edgeK (b : Bool) : Compacts StdSquare :=
  (⊤ : Compacts Horiz).map (fun t => (horizontalEnd b,t)) (continuous_const.prodMk continuous_id)
theorem edgeK_coe (b : Bool) : (edgeK b : Set StdSquare) = range (fun t : Horiz => (horizontalEnd b,t)) := by
  simp [edgeK]

def domainCrossed (V : Set X) (F : EmbeddedTest X) : Prop :=
  ∃ K : Compacts StdSquare, IsPreconnected (K:Set StdSquare) ∧ (F.val '' (K:Set StdSquare)) ⊆ V ∧
    ((K:Set StdSquare) ∩ edgeK false).Nonempty ∧ ((K:Set StdSquare) ∩ edgeK true).Nonempty

theorem embedded_iff_domain [T2Space X] (V : Set X) (F : EmbeddedTest X) :
    embeddedCrossed V F ↔ domainCrossed V F := by
  have emb := (F.val.continuous.isClosedEmbedding F.property).isEmbedding
  simp only [embeddedCrossed,domainCrossed,edgeK_coe]
  constructor
  · rintro ⟨K,hk,con,sub,⟨a,ha,ta,ea⟩,b,hb,tb,eb⟩
    change F.val (horizontalEnd false,ta) = a at ea
    change F.val (horizontalEnd true,tb) = b at eb
    have inran : K ⊆ range F.val := fun _ h => (sub h).1
    have E := image_preimage_eq_of_subset inran
    refine ⟨⟨F.val ⁻¹' K,emb.isInducing.isCompact_preimage' hk inran⟩,
      emb.isInducing.isPreconnected_image.mp (by change IsPreconnected (F.val '' (F.val ⁻¹' K)); rw [E];exact con),?_,?_,?_⟩
    · exact fun _ ⟨_,h,e⟩ => e ▸ (sub h).2
    · exact ⟨(horizontalEnd false,ta),(show F.val (horizontalEnd false,ta) ∈ K by simpa only [← ea] using ha),ta,rfl⟩
    · exact ⟨(horizontalEnd true,tb),(show F.val (horizontalEnd true,tb) ∈ K by simpa only [← eb] using hb),tb,rfl⟩
  · rintro ⟨K,con,col,⟨a,ha,ta,ea⟩,b,hb,tb,eb⟩
    exact ⟨F.val '' (K:Set StdSquare),K.isCompact.image F.val.continuous,
      con.image _ F.val.continuous.continuousOn,(fun x h => ⟨image_subset_range _ _ h,col h⟩),
      ⟨F.val a,mem_image_of_mem _ ha,ta,congrArg F.val ea⟩,
      F.val b,mem_image_of_mem _ hb,tb,congrArg F.val eb⟩

theorem closed_embeddedCrossed [T2Space X] {V : Set X} (v : IsClosed V) :
    IsClosed {F : EmbeddedTest X | embeddedCrossed V F} := by
  let W := {p : EmbeddedTest X × Compacts StdSquare | IsPreconnected (p.2:Set StdSquare) ∧
    (p.1.val '' (p.2:Set StdSquare)) ⊆ V ∧
    ((p.2:Set StdSquare) ∩ edgeK false).Nonempty ∧ ((p.2:Set StdSquare) ∩ edgeK true).Nonempty}
  have cin : Continuous (fun p : EmbeddedTest X × Compacts StdSquare => p.2.map p.1.val p.1.val.continuous) := by
    apply Continuous.compacts_map' continuous_snd
    exact continuous_eval.comp (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk continuous_snd)
  have cw : IsClosed W := (GPSClosedCrossing.closed_connected_compacts.preimage continuous_snd).inter
    (((Compacts.isClosed_subsets_of_isClosed v).preimage cin).inter
      ((GPSClosedCrossing.closed_meeting.preimage (continuous_snd.prodMk (continuous_const (y:=edgeK false)))).inter
        (GPSClosedCrossing.closed_meeting.preimage (continuous_snd.prodMk (continuous_const (y:=edgeK true))))))
  have E : {F : EmbeddedTest X | embeddedCrossed V F} = Prod.fst '' W := by
    ext F
    exact (embedded_iff_domain V F).trans ⟨fun ⟨K,h⟩ => ⟨⟨F,K⟩,h,rfl⟩,fun ⟨⟨_,K⟩,h,rfl⟩=>⟨K,h⟩⟩
  rw [E]
  exact isClosedMap_fst_of_compactSpace _ cw

/-- The non-strict Schramm--Smirnov order: every compact crossing of
the second test contains a crossing of the first. Its strict version is
the interior of this relation in the product of parametrized test spaces. -/
def embeddedOrder (a b : EmbeddedTest X) : Prop := ∀ V : Set X, embeddedCrossed V b → embeddedCrossed V a
def strictEmbeddedOrder (a b : EmbeddedTest X) : Prop :=
  (a,b) ∈ interior {z : EmbeddedTest X × EmbeddedTest X | embeddedOrder z.1 z.2}

instance : GPSHereditary.OpenUpper (@strictEmbeddedOrder X _) where
  above_open _ := isOpen_interior.preimage (continuous_const.prodMk continuous_id)

def fullColoredState [T2Space X] {V : Set X} (v : IsClosed V) :
    GPSHereditary.State (@strictEmbeddedOrder X _) where
  crossed := {F | embeddedCrossed V F}
  closed := closed_embeddedCrossed v
  lower := fun h c => (interior_subset h : embeddedOrder _ _) V c

theorem fullColoredState_exact [T2Space X] {V : Set X} (v : IsClosed V) (F : EmbeddedTest X) :
    F ∈ (fullColoredState v).crossed ↔ embeddedCrossed V F := Iff.rfl
#print axioms closed_embeddedCrossed
#print axioms fullColoredState_exact
end KiwiLean.R404.GPSQuad
