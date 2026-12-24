import KiwiLean.S0047.CriticalHookIsolatedColor
import TauCeti.Combinatorics.Young.SkewTableau

/-! Model a bounded semistandard skew tableau by a function on its actual
finite cells. For isolated boxes both the weak-row and strict-column tests
are independent of the additional letter. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Finset
open scoped Classical
noncomputable section

abbrev CellSet (p q:YoungDiagram):=↥(q.cells\p.cells)

def LabelOK {n:ℕ} {p q:YoungDiagram} (f:CellSet p q→Fin n) : Prop :=
  ∀u v, (u.val.1=v.val.1→u.val.2<v.val.2→f u≤f v) ∧
          (u.val.2=v.val.2→u.val.1<v.val.1→f u<f v)

abbrev Labels (n:ℕ) (p q:YoungDiagram):={f:CellSet p q→Fin n // LabelOK f}

def tabLabels {n:ℕ} {p q:YoungDiagram} (T:BoundedSkewSSYT n p q) : Labels n p q := by
  refine ⟨fun u=>⟨T.1 u.val.1 u.val.2,T.entry_lt u.property⟩,?_⟩
  rintro ⟨⟨i,j⟩,hu⟩ ⟨⟨k,l⟩,hv⟩
  obtain ⟨_,un⟩:=mem_sdiff.mp hu;obtain ⟨vo,_⟩:=mem_sdiff.mp hv
  constructor
  · rintro rfl hj;exact T.1.row_weak hj vo
  · rintro rfl hi;exact T.1.col_strict hi un vo

private def labelValue {n:ℕ} {p q:YoungDiagram} (f:Labels n p q) (i j:ℕ) : ℕ :=
  if h:(i,j)∈q.cells\p.cells then f.val ⟨(i,j),h⟩ else 0

private lemma labelValue_at {n:ℕ} {p q:YoungDiagram} (f:Labels n p q) {i j:ℕ}
    (h:(i,j)∈q.cells\p.cells) : labelValue f i j=(f.val ⟨(i,j),h⟩).val := by
  simp [labelValue,h]

def labelsTab {n:ℕ} {p q:YoungDiagram} (sub:p≤q) (f:Labels n p q) : BoundedSkewSSYT n p q := by
  refine ⟨⟨labelValue f,sub,?_,?_,?_,?_⟩,?_⟩
  · intro i j k hj a b
    have H₁:(i,j)∈q.cells\p.cells:=mem_sdiff.mpr ⟨q.up_left_mem le_rfl hj.le b,a⟩
    have H₂:(i,k)∈q.cells\p.cells:=mem_sdiff.mpr ⟨b,fun h=>a (p.up_left_mem le_rfl hj.le h)⟩
    rw [labelValue_at _ H₁,labelValue_at _ H₂];exact (f.property ⟨_,H₁⟩ ⟨_,H₂⟩).1 rfl hj
  · intro i k j hi a b
    have H₁:(i,j)∈q.cells\p.cells:=mem_sdiff.mpr ⟨q.up_left_mem hi.le le_rfl b,a⟩
    have H₂:(k,j)∈q.cells\p.cells:=mem_sdiff.mpr ⟨b,fun h=>a (p.up_left_mem hi.le le_rfl h)⟩
    rw [labelValue_at _ H₁,labelValue_at _ H₂];exact (f.property ⟨_,H₁⟩ ⟨_,H₂⟩).2 rfl hi
  · intro i j h;simp [labelValue,h]
  · intro i j h;simp [labelValue,h]
  · intro i j h; change labelValue f i j < n;rw [labelValue_at _ h];exact (f.val ⟨(i,j),h⟩).isLt

theorem labelsTab_at {n:ℕ} {p q:YoungDiagram} (sub:p≤q) (f:Labels n p q) (u:CellSet p q) :
  (labelsTab sub f).1 u.val.1 u.val.2=(f.val u).val := by
  cases u with | mk x hx => cases x with | mk i j => exact labelValue_at f hx

def tabLabelsEquiv {n:ℕ} {p q:YoungDiagram} (h:p≤q) : BoundedSkewSSYT n p q ≃ Labels n p q where
  toFun:=tabLabels
  invFun:=labelsTab h
  left_inv t:=by
    apply BoundedSkewSSYT.ext;intro i j hj
    exact labelsTab_at h (tabLabels t) ⟨(i,j),hj⟩
  right_inv f:=by
    apply Subtype.ext;funext u;apply Fin.ext
    exact labelsTab_at h f u

#print axioms tabLabelsEquiv
end
end KiwiLean.S0047.CriticalHook
