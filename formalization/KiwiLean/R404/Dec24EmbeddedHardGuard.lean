import KiwiLean.R404.Dec24EmbeddedTestProjection
/-! An actual open neighborhood in the space of *all* square embeddings
around a hard native quad. Every colored compact connected crossing of
any embedded square in the neighborhood yields a genuine crossing of
the fixed easier native chart. No path-connectedness or extension of
the perturbation to a global homeomorphism is used. -/
noncomputable section
namespace KiwiLean.R404.GPSQuad
open Set TopologicalSpace Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

def embeddedCrossed (V : Set X) (F : EmbeddedTest X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ K ⊆ range F.val ∩ V ∧
    (K ∩ range (fun t : Horiz => F.val (horizontalEnd false,t))).Nonempty ∧
    (K ∩ range (fun t : Horiz => F.val (horizontalEnd true,t))).Nonempty

theorem embeddedCrossed_chart (V : Set X) (q : Quad X) :
    embeddedCrossed V (embeddedTest q) ↔ crossed V q := by
  simp only [embeddedCrossed,crossed,embeddedTest_range,embeddedTest_side]

def hardGuard (q : Quad X) (F : EmbeddedTest X) : Prop :=
  (∀ t : Horiz, (q.chart (F.val (horizontalEnd false,t))).1 < q.left) ∧
  (∀ t : Horiz, q.right < (q.chart (F.val (horizontalEnd true,t))).1) ∧
  (∀ t : StdSquare, |(q.chart (F.val t)).2| < q.halfWidth)

private theorem open_forall_compact {Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A] [CompactSpace A]
    {T : Set (Z × A)} (ht : IsOpen T) : IsOpen {z : Z | ∀ a : A, (z,a) ∈ T} := by
  have H := open_all_moving (k:=fun _ : Z => (⊤ : Compacts A)) continuous_const ht
  convert H using 1
  ext z
  exact ⟨fun h a _ => h a, fun h a => h a (Set.mem_univ a)⟩

theorem isOpen_hardGuard (q : Quad X) : IsOpen {F : EmbeddedTest X | hardGuard q F} := by
  have E : Continuous (fun z : EmbeddedTest X × StdSquare => z.1.val z.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have S (b : Bool) : Continuous (fun z : EmbeddedTest X × Horiz => z.1.val (horizontalEnd b,z.2)) :=
    E.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have L := open_forall_compact (T:={z : EmbeddedTest X × Horiz | (q.chart (z.1.val (horizontalEnd false,z.2))).1 < q.left})
    (isOpen_lt ((q.chart.continuous.comp (S false)).fst) continuous_const)
  have H := open_forall_compact (T:={z : EmbeddedTest X × Horiz | q.right < (q.chart (z.1.val (horizontalEnd true,z.2))).1})
    (isOpen_lt continuous_const ((q.chart.continuous.comp (S true)).fst))
  have W := open_forall_compact (T:={z : EmbeddedTest X × StdSquare | |(q.chart (z.1.val z.2)).2| < q.halfWidth})
    (isOpen_lt (q.chart.continuous.comp E).snd.abs continuous_const)
  exact L.inter (H.inter W)

theorem hardGuard_chart {q Q : Quad X} (ord : Robust q Q) : hardGuard q (embeddedTest Q) := by
  refine ⟨?_,?_,?_⟩
  · intro t; apply ord.1; rw [←embeddedTest_side Q false];exact mem_range_self t
  · intro t; apply ord.2.1; rw [←embeddedTest_side Q true];exact mem_range_self t
  · intro t; apply ord.2.2; rw [←embeddedTest_range Q];exact mem_range_self t

theorem hardGuard_pull [T2Space X] {q : Quad X} {F : EmbeddedTest X} (ord : hardGuard q F) {V : Set X}
    (c : embeddedCrossed V F) : crossed V q := by
  obtain ⟨K,hk,con,sub,⟨a,ha,ta,ea⟩,b,hb,tb,eb⟩ := c
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp con
  let height (x : K) := (q.chart x.val).1
  have ch : Continuous height := (q.chart.continuous.comp continuous_subtype_val).fst
  obtain ⟨H,hc,hconn,hband,⟨l,hl,eql⟩,u,hu,equ⟩ := GPSContinuum.strip_component ch q.left_lt_right
    ⟨⟨a,ha⟩,ea ▸ (ord.1 ta).le⟩ ⟨⟨b,hb⟩,eb ▸ (ord.2.1 tb).le⟩
  have wide (x : K) : |(q.chart x.val).2| ≤ q.halfWidth := by
    obtain ⟨t,xt⟩ := (sub x.prop).1
    exact xt ▸ (ord.2.2 t).le
  refine ⟨Subtype.val '' H,hc.image continuous_subtype_val,hconn.isPreconnected.image _ continuous_subtype_val.continuousOn,
    ?_,⟨l,mem_image_of_mem _ hl,?_,wide l⟩,u,mem_image_of_mem _ hu,?_,wide u⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨(hband hx).1,(hband hx).2,wide x⟩,(sub x.prop).2⟩
  · exact eql
  · exact equ

#print axioms isOpen_hardGuard
#print axioms hardGuard_pull
end KiwiLean.R404.GPSQuad
