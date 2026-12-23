import KiwiLean.R412.SearchMetadataExpandedInput
import KiwiLean.R412.SearchMetadataOrdinalLabels
import KiwiLean.R412.SearchMetadataSnapshotFilter
/-! Full-cardinality chart-test rows and the separate unexpanded
blueprint name array. All labels, source vertices and global edges use
the actual stored list equivalences; no arbitrary Fin equivalence. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
local notation "D" => ((S).ordinals K).1
variable [Nonempty a.z.2.key.Cells]
local notation "G" => a.w.toCode p scr a.o List.mem_finRange
local notation "P" => ((S).testDesk D ((G).l+1)).1
theorem testNames_length : (P).names.data.length=scr.1.val*((G).l+1):=(pairBook_spec scr.1.val ((G).l+1) (S).width).2.1
theorem actual_test_rows :
    DeskAgrees (repeatScript (rebaseScript (D).es scr) ((G).l+1) (P).names) (S).width (P).cells :=
  (S).testDesk_model D rfl ((G).l+1)
theorem actual_plan_name (i:Fin scr.1.val):
    PanelForms.selector (rebaseScript (D).es scr) (fun x=>((S).ordinalTag D x).1) i=
      FinBook.rename (D).xs (D).es ((G).print.name i) := by
  have B:(fun x=>((S).ordinalTag D x).1)=a.w.tag ∘ (D).xs.equiv :=
    funext <| fun x=>((S).ordinalTag_exact D x).trans (a.colour ((D).xs.equiv x))
  rw [B];exact rebase_selector (D).es (D).xs scr a.w.tag i
theorem actual_test_name_width (i:(P).names.Id):
    PanelForms.selector (repeatScript (rebaseScript (D).es scr) ((G).l+1) (P).names) (fun x=>((S).ordinalTag D x).1) i=
      FinBook.rename (D).xs (D).es ((G).chart.names ((P).names.equiv i)) ∧
    (pairWidth (P).names (S).width i).1.read=(G).chart.width ((P).names.equiv i) := by
  exact ⟨a.actual_plan_name p scr ((P).names.equiv i).1,(pairWidth_spec (P).names (S).width i).1⟩
theorem actual_ordinal_masks (e:(D).es.Id) (x:(D).xs.Id):
    (((S).ordinalForbidden D e x).1=true↔(D).xs.equiv x∈(G).chart.forbidden ((D).es.equiv e)) ∧
    (((S).ordinalAux D x).1=true↔(D).xs.equiv x∈(G).aux) := by
  have R:=snapshot_guards a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits ((D).es.equiv e) ((D).xs.equiv x)
  rw [(S).ordinalForbidden_exact,(S).ordinalAux_exact]
  exact ⟨R.2.1,(List.mem_toFinset (l:=(S).guards.aux) (a:=(D).xs.equiv x)).symm.trans (congrArg (fun t:Finset (a.z.2.key.Points (X:=Fin a.n))=>(D).xs.equiv x∈t) R.2.2).to_iff⟩
#print axioms testNames_length
#print axioms actual_test_rows
#print axioms actual_plan_name
#print axioms actual_test_name_width
#print axioms actual_ordinal_masks
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
