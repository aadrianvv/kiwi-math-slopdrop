import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
/-! Label all slots simultaneously from incidence sets. In each column the
letters are strictly ascending and the resulting WORD has exactly the original
integral margins; no choice of compatible permutations/content is assumed. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

def slotColor {d:ℕ} (S:Finset (Fin d)) : Fin S.card → Fin d := S.orderEmbOfFin rfl

theorem slot_mono {d:ℕ} (S:Finset (Fin d)) : StrictMono (slotColor S):=
  (S.orderEmbOfFin rfl).strictMono

theorem one_column {d:ℕ} (S:Finset (Fin d)) (c:Fin d):
    (∑i:Fin S.card,if slotColor S i=c then 1 else 0)=(if c∈S then 1 else 0):=by
  by_cases h:c∈S
  · let e:= S.orderIsoOfFin (k:=S.card) rfl
    let x:=e.symm ⟨c,h⟩
    have H(i:Fin S.card):slotColor S i=c ↔ i=x:=by
      constructor
      · intro w;apply e.injective;rw [show e x=⟨c,h⟩ from e.apply_symm_apply _]
        exact Subtype.ext w
      · rintro rfl;exact congrArg Subtype.val (e.apply_symm_apply ⟨c,h⟩)
    simp [h,H]
  · have H(i:Fin S.card):slotColor S i ≠c:=by
      intro e;apply h;rw [←e];exact S.orderEmbOfFin_mem rfl i
    simp [h,H]

theorem genuine_content {J:Type*} [Fintype J] {d:ℕ} (S:J→Finset (Fin d)) (demand:Fin d→ℕ)
    (margin:∀c,(univ.filter (fun k=>c∈S k)).card=demand c):
    ∃w:∀k,Fin (S k).card→Fin d,(∀k,StrictMono (w k)) ∧
      (∀c,(∑k:J,∑i,if w k i=c then 1 else 0)=demand c):=by
  refine ⟨fun k=>slotColor (S k),fun k=>slot_mono _,?_⟩
  intro c;simp only [one_column];rw [←card_filter];exact margin c

theorem low_height_forces_coincidence {K I V:Type*} {j:ℕ} (jpos:0<j)
    (u:Fin j→I) (level:I→Fin (j-1)) (A:Fin (j-1)→K→V) (N:I→K→V)
    (same:∀i,N i=A (level i)):
    ∃a b:Fin j,a≠b ∧ N (u a)=N (u b):=by
  have H:¬Function.Injective (fun i=>level (u i)):=by
    intro w;have h:=Fintype.card_le_of_injective _ w;simp only [Fintype.card_fin] at h;omega
  obtain ⟨a,b,e,ne⟩:=Function.not_injective_iff.mp H
  exact ⟨a,b,ne,by rw [same,same,e]⟩

#print axioms genuine_content
#print axioms low_height_forces_coincidence
end
end KiwiLean.S0047.NarrowGate
