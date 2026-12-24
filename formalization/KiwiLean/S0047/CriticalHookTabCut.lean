import KiwiLean.S0047.CriticalHookTabLabels
import TauCeti.Combinatorics.Young.Interlacing

/-! Branching for skew, not only straight, semistandard tableaux: erase the
largest letter to obtain a genuine intermediate Young diagram, and restore it
on the horizontal strip. Adapted from the straight-tableau construction of the
Tau Ceti contributors (`TauCeti.Combinatorics.Young.Interlacing`, Apache-2.0).
The inner diagram is retained even when the small alphabet is empty. -/
namespace KiwiLean.S0047.CriticalHook.SkewPieri
open TauCeti Finset
open scoped Classical
noncomputable section

variable {n:ℕ} {a z y:YoungDiagram}

lemma cell_mono (T:SkewSemistandardYoungTableau a z) {w v:ℕ×ℕ}
    (wz:w≤v) (ha:w∉a) (hv:v∈z) : T w.1 w.2≤T v.1 v.2 := by
  obtain ⟨i,j⟩:=w;obtain ⟨k,l⟩:=v;obtain ⟨hik,hjl⟩:=wz
  have K:(i,l)∈z:=z.up_left_mem hik le_rfl hv
  have W:(i,l)∉a:=fun h=>ha (a.up_left_mem le_rfl hjl h)
  calc
    _≤T i l:=T.row_weak_of_le hjl K
    _≤_:=by rcases hik.eq_or_lt with rfl|e;exact le_rfl;exact (T.col_strict e W hv).le

def cut (T:BoundedSkewSSYT (n+1) a z) : YoungDiagram where
  cells:=z.cells.filter (fun v=>v∈a ∨ T.1 v.1 v.2<n)
  isLowerSet:=by
    intro v w wv hv
    change v∈z.cells.filter _ at hv;change w∈z.cells.filter _
    obtain ⟨vz,va|vs⟩:=mem_filter.mp hv
    · exact mem_filter.mpr ⟨z.isLowerSet wv vz,Or.inl (a.isLowerSet wv va)⟩
    · refine mem_filter.mpr ⟨z.isLowerSet wv vz,?_⟩
      by_cases wa:w∈a;exact Or.inl wa;exact Or.inr ((cell_mono T.1 wv wa vz).trans_lt vs)

lemma cut_mem (T:BoundedSkewSSYT (n+1) a z) {v:ℕ×ℕ} : v∈cut T ↔ v∈z ∧ (v∈a ∨ T.1 v.1 v.2<n) := mem_filter
lemma inner_cut (T:BoundedSkewSSYT (n+1) a z) : a≤cut T :=fun _ h=>cut_mem T |>.mpr ⟨T.1.le h,Or.inl h⟩
lemma cut_le (T:BoundedSkewSSYT (n+1) a z) : cut T≤z :=fun _ h=>(cut_mem T |>.mp h).1
lemma cut_interlaces (T:BoundedSkewSSYT (n+1) a z) : z.InterlacedBy (cut T) := by
  intro i;refine ⟨YoungDiagram.le_rowLen_of_forall_mem (fun j hj=>?_),YoungDiagram.rowLen_le_of_le (cut_le T) i⟩
  have big:(i+1,j)∈z:=YoungDiagram.mem_iff_lt_rowLen.mpr hj
  apply (cut_mem T).mpr;refine ⟨z.up_left_mem (Nat.le_succ i) le_rfl big,?_⟩
  by_cases sm:(i,j)∈a;exact Or.inl sm
  have nb:(i+1,j)∉a:=fun h=>sm (a.up_left_mem (Nat.le_succ i) le_rfl h)
  have A:=T.1.col_strict (Nat.lt_succ_self i) sm big
  have B:=T.entry_lt (mem_sdiff.mpr ⟨big,nb⟩)
  exact Or.inr (show T.1 i j<n from A.trans_le (Nat.le_of_lt_succ B))

lemma low_at (T:BoundedSkewSSYT (n+1) a z) (e:cut T=y) (j:CellSet a y) : T.1 j.val.1 j.val.2<n := by
  have h:=mem_sdiff.mp j.property
  have r:j.val∈cut T:=e ▸ h.1
  exact ((cut_mem T).mp r).2.resolve_left h.2

/-- Small entries on an intermediate shape already identified by an equation. -/
def lowerLabels (T:BoundedSkewSSYT (n+1) a z) (e:cut T=y) : Labels n a y := by
  refine ⟨fun j=>⟨T.1 j.val.1 j.val.2,low_at T e j⟩,?_⟩
  intro j k
  have kz:k.val∈z:=cut_le T (e ▸ (mem_sdiff.mp k.property).1)
  constructor
  · intro s l;change T.1 j.val.1 j.val.2≤T.1 k.val.1 k.val.2
    rw [s];exact T.1.row_weak l kz
  · intro s l;change T.1 j.val.1 j.val.2<T.1 k.val.1 k.val.2
    have ja:(j.val.1,j.val.2)∉a:=(mem_sdiff.mp j.property).2
    rw [s] at ja ⊢;exact T.1.col_strict l ja kz

def lower (T:BoundedSkewSSYT (n+1) a z) (e:cut T=y) : BoundedSkewSSYT n a y :=
  labelsTab (e ▸ inner_cut T) (lowerLabels T e)

lemma lower_at (T:BoundedSkewSSYT (n+1) a z) (e:cut T=y) {i j:ℕ} (h:(i,j)∈y.cells\a.cells) :
  (lower T e).1 i j=T.1 i j:=labelsTab_at _ (lowerLabels T e) ⟨(i,j),h⟩

private def fillVal (T:BoundedSkewSSYT n a y) (v:CellSet a z) : Fin (n+1) :=
  if h:v.val∈y then ⟨T.1 v.val.1 v.val.2,(T.entry_lt (mem_sdiff.mpr ⟨h,(mem_sdiff.mp v.property).2⟩)).trans_le (Nat.le_succ n)⟩ else Fin.last n

def higherLabels (hs:z.InterlacedBy y) (T:BoundedSkewSSYT n a y) : Labels (n+1) a z := by
  refine ⟨fillVal T,?_⟩;intro u v;constructor
  · intro s lt
    by_cases v0:v.val∈y
    · have u0:u.val∈y:=y.up_left_mem (le_of_eq s) lt.le v0
      simp only [fillVal,dite_eq_left u0,dite_eq_left v0,Fin.mk_le_mk];rw [s];exact T.1.row_weak lt v0
    · simp only [fillVal,dite_eq_right v0];exact Fin.le_last _
  · intro s lt
    have u0:u.val∈y:=by
      have vo:(v.val.1,u.val.2)∈z:=by rw [s];exact (mem_sdiff.mp v.property).1
      exact hs.mem_of_lt lt vo
    simp only [fillVal,dite_eq_left u0]
    by_cases v0:v.val∈y
    · simp only [dite_eq_left v0,Fin.mk_lt_mk]
      have ua:(u.val.1,u.val.2)∉a:=(mem_sdiff.mp u.property).2
      rw [s] at ua ⊢;exact T.1.col_strict lt ua v0
    · simp only [dite_eq_right v0,Fin.lt_def,Fin.val_last]
      exact T.entry_lt (mem_sdiff.mpr ⟨u0,(mem_sdiff.mp u.property).2⟩)

def higher (hs:z.InterlacedBy y) (T:BoundedSkewSSYT n a y) : BoundedSkewSSYT (n+1) a z :=
  labelsTab (T.1.le.trans hs.le) (higherLabels hs T)

lemma higher_at (hs:z.InterlacedBy y) (T:BoundedSkewSSYT n a y) {i j:ℕ} (h:(i,j)∈z.cells\a.cells) :
  (higher hs T).1 i j=(if (i,j)∈y then T.1 i j else n) := by
  rw [show (higher hs T).1 i j=(@fillVal n a z y T ⟨(i,j),h⟩).val from labelsTab_at _ (higherLabels hs T) ⟨(i,j),h⟩]
  by_cases k:(i,j)∈y <;> simp [fillVal,k]

lemma cut_higher (hs:z.InterlacedBy y) (T:BoundedSkewSSYT n a y) : cut (higher hs T)=y := by
  ext v;rcases v with ⟨i,j⟩;rw [YoungDiagram.mem_cells,YoungDiagram.mem_cells,cut_mem];constructor
  · rintro ⟨vz,va|low⟩;exact T.1.le va
    by_contra v0;have va:(i,j)∉a:=fun h=>v0 (T.1.le h)
    rw [higher_at hs T (mem_sdiff.mpr ⟨vz,va⟩),ite_eq_right v0] at low;omega
  · intro yy;refine ⟨hs.le yy,?_⟩;by_cases va:(i,j)∈a;exact Or.inl va
    rw [higher_at hs T (mem_sdiff.mpr ⟨hs.le yy,va⟩),ite_eq_left yy];exact Or.inr (T.entry_lt (mem_sdiff.mpr ⟨yy,va⟩))

def fiber (hs:z.InterlacedBy y) : {T:BoundedSkewSSYT (n+1) a z // cut T=y} ≃ BoundedSkewSSYT n a y where
  toFun T:=lower T.val T.property
  invFun T:=⟨higher hs T,cut_higher hs T⟩
  left_inv t:=by
    apply Subtype.ext;apply BoundedSkewSSYT.ext;intro i j h
    rw [higher_at hs _ h];by_cases ys:(i,j)∈y
    · rw [ite_eq_left ys];exact lower_at _ _ (mem_sdiff.mpr ⟨ys,(mem_sdiff.mp h).2⟩)
    · rw [ite_eq_right ys];have upper:=t.val.entry_lt h
      have hh:¬t.val.1 i j<n:=fun h0=>ys (t.property ▸ (cut_mem t.val).mpr ⟨(mem_sdiff.mp h).1,Or.inr h0⟩)
      omega
  right_inv t:=by
    apply BoundedSkewSSYT.ext;intro i j h
    rw [lower_at _ _ h,higher_at hs _ (mem_sdiff.mpr ⟨hs.le (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩),ite_eq_left (show (i,j)∈y from (mem_sdiff.mp h).1)]

#print axioms cut_interlaces
#print axioms fiber
end
end KiwiLean.S0047.CriticalHook.SkewPieri
