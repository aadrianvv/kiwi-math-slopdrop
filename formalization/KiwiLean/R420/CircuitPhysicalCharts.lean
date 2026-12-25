import KiwiLean.R420.CircuitOrdinaryCell
import KiwiLean.R420.CircuitSimpleTables
import KiwiLean.R420.CircuitIndexPrediction

/-! # The unlabelled physical chamber invariant

In a full ambient support space some angular coordinates can be entirely
inactive. The invariant is required in every genuine reindexing of the
actual facet and contact table. Each ordinary chamber has at least one
such reindexing with a shell and a positive trace, and the invariant
is constant along every connected family of individually simple fibers.
-/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature Module Filter
open scoped Topology
set_option autoImplicit false
universe w
variable {V W : Type w} [Fintype V] {d e : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

def ActualChart (R : DualPivot.RowFrame H d) (s : V→ℝ) [Fintype W]
    (f : W↪V) (Δ : Complex W) : Prop :=
  (∀j,j∈Set.range f ↔ DualPivot.Contact H s j) ∧
  ∀S,sideFace f Δ S ↔ DualPivot.basisFace R s S

def GoodAt (R : DualPivot.RowFrame H d) (s : V→ℝ) : Prop :=
  ∀ (T : Type w) [Fintype T] [DecidableEq T] [Nonempty T] (f : T↪V) (Δ : Complex T),
    ActualChart R s f Δ → ∀tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ,
      PositiveTrace Δ (rowOn θ f) tr → ∀i r,i+i+r=d → correctIndices Δ (rowOn θ f) tr (s∘f) i r

def lives (A : Submodule ℝ (V→ℝ)) (s : V→ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (DualPivot.Contact A s)

theorem mem_lives (A : Submodule ℝ (V→ℝ)) (s : V→ℝ) (j : V) :
    j∈lives A s ↔ DualPivot.Contact A s j := by classical simp [lives]

theorem some_live (dim : finrank ℝ H=d) (hd : 0<d) (s : V→ℝ)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<s j) :
    Nonempty (lives H s) := by
  have ok : DualPivot.Feasible s (0 : H) := fun j=>(positive j).le
  obtain ⟨z,_⟩ := DualPivot.extend_to_node center _ ok
  have card := DualPivot.enough_tight z dim
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hd.trans_le card)
  exact ⟨j,(mem_lives _ _ _).mpr ⟨z.val,z.property.1,DualPivot.mem_active.mp hj⟩⟩

def livesMap (A : Submodule ℝ (V→ℝ)) (s : V→ℝ) : ↥(lives A s)↪V :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem livesMap_range (A : Submodule ℝ (V→ℝ)) (s : V→ℝ) (j : V) :
    j∈Set.range (livesMap A s) ↔ DualPivot.Contact A s j := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (mem_lives _ _ _).mp x.property
  exact fun h=>⟨⟨j,(mem_lives _ _ _).mpr h⟩,rfl⟩

variable [DecidableEq V]
theorem canonical_chart (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d) (hd : 0<d)
    (s : V→ℝ) (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<s j)
    (simple : ∀z : DualPivot.Nodes H s,(DualPivot.active s z.val).card=d) :
    let f := livesMap H s
    ∃ (Δ : Complex ↥(lives H s)) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ),
      ActualChart R s f Δ ∧ PositiveTrace Δ (rowOn θ f) tr ∧
      Interpolates Δ (rowOn θ f) ∧ Nonempty (Shell Δ d) := by
  classical
  let _ := some_live dim hd s center positive
  let f := livesMap H s
  let live := livesMap_range H s
  let Δ := DualPivot.chamberComplex R f live center positive simple
  obtain ⟨sh,ip,tr,pt⟩ := physical_data R dim f s live center positive simple
  exact ⟨Δ,tr,⟨live,DualPivot.chamber_ambient_faces R f live center positive simple⟩,pt,ip,sh⟩

omit [DecidableEq V] in
theorem chart_const [Fintype W] (R : DualPivot.RowFrame H d)
    (K : Set (V→ℝ)) (conn : IsPreconnected K)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (simple : ∀s∈K,∀z : DualPivot.Nodes H s,(DualPivot.active s z.val).card=d)
    {a b : V→ℝ} (ha : a∈K) (hb : b∈K) (f : W↪V) (Δ : Complex W) :
    ActualChart R a f Δ → ActualChart R b f Δ := by
  intro chart
  have tab := DualPivot.allsimple_table R K conn simple ha hb
  refine ⟨fun j=>(chart.1 j).trans ?_,fun S=>(chart.2 S).trans (tab S)⟩
  rw [DualPivot.contact_singleton R center (simple _ ha),DualPivot.contact_singleton R center (simple _ hb)]
  exact tab {j}

theorem chart_index_const [Fintype W] [DecidableEq W] [Nonempty W] (R : DualPivot.RowFrame H d)
    (dim : finrank ℝ H=d) (edge : e+1=d) (lower : HRIn.{w} e)
    (K : Set (V→ℝ)) (conn : IsPreconnected K) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (positive : ∀s∈K,∀j,0<s j)
    (simple : ∀s∈K,∀z : DualPivot.Nodes H s,(DualPivot.active s z.val).card=d)
    {a b : V→ℝ} (ha : a∈K) (hb : b∈K) (f : W↪V) (Δ : Complex W)
    (present : ActualChart R a f Δ) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (pt : PositiveTrace Δ (rowOn θ f) tr) (i r : ℕ) (size : i+i+r=d) :
    correctIndices Δ (rowOn θ f) tr (b∘f) i r ↔ correctIndices Δ (rowOn θ f) tr (a∘f) i r := by
  have tables (s) (hs : s∈K) := chart_const R K conn center simple ha hs f Δ present
  have q := ordinary_chamber_indices R dim f Δ K conn a b ha hb center
    (fun s hs=>⟨positive s hs,simple s hs,(tables s hs).1,(tables s hs).2⟩) edge lower tr pt i r size
  unfold correctIndices
  rw [show pos (rawSigned Δ (rowOn θ f) (b∘f) tr i r)=_ from q.1,
      show neg (rawSigned Δ (rowOn θ f) (b∘f) tr i r)=_ from q.2]

theorem good_on_simple_family (R : DualPivot.RowFrame H d)
    (dim : finrank ℝ H=d) (edge : e+1=d) (lower : HRIn.{w} e)
    (K : Set (V→ℝ)) (conn : IsPreconnected K) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (positive : ∀s∈K,∀j,0<s j)
    (simple : ∀s∈K,∀z : DualPivot.Nodes H s,(DualPivot.active s z.val).card=d)
    {a b : V→ℝ} (ha : a∈K) (hb : b∈K) (pa : GoodAt R a) : GoodAt R b := by
  intro W _ _ _ f Δ cb tr pt i r size
  have ca := chart_const R K conn center simple hb ha f Δ cb
  exact (chart_index_const R dim edge lower K conn center positive simple ha hb f Δ ca tr pt i r size).mpr
    (pa W f Δ ca tr pt i r size)

#print axioms canonical_chart
#print axioms good_on_simple_family
end KiwiLean.R420.Wall
