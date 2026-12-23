import KiwiLean.R412.SearchPanelForms
import KiwiLean.R412.GuardNames

/-! Legal names can be hardwired in a fixed-host table. The membership test is
identical for every source graph and even for every choice of its whole tag
function. A legal physical name of bounded cardinalities is included; illegal
shapes need not be presented to the guarded random program. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.SplitTree
variable {V F V' F' : Type} (T : SplitTree V F) (i : V' ≃ V) (j : F' ≃ F)

def pullShape : SplitTree V' F' where
  side f x := T.side (j f) (i x)
  u f := i.symm (T.u (j f))
  v f := i.symm (T.v (j f))
  cost f := T.cost (j f)
  nn _ := T.nn _
  start f := by simpa only [Equiv.apply_symm_apply] using T.start (j f)
  finish f := by simpa only [Equiv.apply_symm_apply] using T.finish (j f)
  other f k hn := by
    simpa only [Equiv.apply_symm_apply] using T.other (j f) (j k) (fun h => hn (j.injective h))
  compatible f k := by
    obtain ⟨a,b,h⟩ := T.compatible (j f) (j k)
    exact ⟨a,b,fun x => h (i x)⟩
  connected P x y hx hy := by
    obtain ⟨f,h⟩ := T.connected (fun v => P (i.symm v)) (i x) (i y)
      (by simpa only [Equiv.symm_apply_apply] using hx)
      (by simpa only [Equiv.symm_apply_apply] using hy)
    exact ⟨j.symm f,by simpa only [Equiv.apply_symm_apply] using h⟩

end KiwiLean.R412.SplitTree

namespace KiwiLean.R412.Perturbation.Exact.PanelForms
variable {X E : Type} {n m k : ℕ}

abbrev interpret (p : Form E n m k) (tag : X → Bool) : Name X E :=
  read (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) p tag

def staticLegal (p : Form E n m k) : Prop :=
  (interpret p (fun _ : Unit => false)).Legal

theorem independent (p : Form E n m k) (tag : X → Bool) :
    (interpret p tag).Legal ↔ staticLegal p := by
  rcases p with ⟨side,u,v,base,rev,back,front,o,leaf,g,a,b⟩
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,h₂,h₃⟩

theorem pack_legal (A : Name X E) (H : A.Legal)
    (i : A.V ≃ Fin n) (j : A.F ≃ Fin m) (t : A.K ≃ Fin k) :
    staticLegal (pack A i j t) := by
  obtain ⟨T,hs,hu,hv⟩ := H.shape
  refine ⟨H.inj.comp j.symm.injective,⟨T.pullShape i.symm j.symm,?_,?_,?_⟩,?_⟩
  · change (fun f v => A.side (j.symm f) (i.symm v)) = _
    rw [hs]; rfl
  · change (fun f => i (A.u (j.symm f))) = _
    rw [hu]; rfl
  · change (fun f => i (A.v (j.symm f))) = _
    rw [hv]; rfl
  change A.side (j.symm (j A.g)) (i.symm (i (A.leaf (t.symm (t A.a))))) ≠
    A.side (j.symm (j A.g)) (i.symm (i (A.leaf (t.symm (t A.b)))))
  simpa only [Equiv.symm_apply_apply] using H.sep

def approved [Fintype E] (v e l : ℕ) : List (Stock E v e l) :=
  (book v e l).filter (fun s => decide (staticLegal s.2.2.2))

theorem approved_valid [Fintype E] {v e l : ℕ} (s : Stock E v e l)
    (hs : s ∈ approved v e l) (tag : X → Bool) :
    (interpret s.2.2.2 tag).Legal :=
  (independent _ _).mpr (of_decide_eq_true (List.mem_filter.mp hs).2)

theorem approved_covers [Fintype E] (A : Name X E) (ha : A.Legal) [Fintype A.V]
    {v e l : ℕ} (hv : Fintype.card A.V ≤ v) (he : Fintype.card A.F ≤ e) (hl : Fintype.card A.K ≤ l) :
    ∃ (s : Stock E v e l), s ∈ approved v e l ∧
      ∃ (i : A.V ≃ Fin s.1.val) (j : A.F ≃ Fin s.2.1.val) (t : A.K ≃ Fin s.2.2.1.val),
        read i j t s.2.2.2 A.tag = A := by
  let i := Fintype.equivFin A.V
  let j := Fintype.equivFin A.F
  let t := Fintype.equivFin A.K
  let s : Stock E v e l := ⟨⟨_,Nat.lt_succ_of_le hv⟩,⟨_,Nat.lt_succ_of_le he⟩,
    ⟨_,Nat.lt_succ_of_le hl⟩,pack A i j t⟩
  exact ⟨s,List.mem_filter.mpr ⟨in_book s,decide_eq_true (pack_legal A ha i j t)⟩,i,j,t,read_pack A i j t⟩

#print axioms approved_valid
#print axioms approved_covers
end KiwiLean.R412.Perturbation.Exact.PanelForms
