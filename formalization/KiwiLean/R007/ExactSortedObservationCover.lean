import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
/-! Place finitely many arbitrary, repeated or unsorted observation
times into a single increasing grid containing both end points.
No mesh parameter or probabilistic hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open Finset
theorem sorted_cover {a b:ℝ}(h:a≤b){I:Type}[Fintype I](f:I→ℝ)(win:∀i,a≤f i ∧ f i≤b):
    ∃(N:ℕ)(t:ℕ→ℝ)(e:I→Fin (N+1)),t 0=a ∧ t N=b ∧ (∀i<N,t i≤t (i+1)) ∧
      (∀i≤N,a≤t i) ∧ ∀i,t (e i)=f i:=by
  classical
  let S:=insert a (insert b (univ.image f))
  have ha:a∈S:=mem_insert_self .. 
  have hb:b∈S:=mem_insert_of_mem (mem_insert_self ..)
  have incl(i):f i∈S:=mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))
  have cap(x:ℝ)(hx:x∈S):a≤x ∧ x≤b:=by
    rcases (mem_insert.mp hx) with E|hx
    · subst x;exact ⟨le_rfl,h⟩
    rcases mem_insert.mp hx with E|hx
    · subst x;exact ⟨h,le_rfl⟩
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact win i
  let N:=S.card-1
  have P:0<S.card:=card_pos.mpr ⟨_,ha⟩
  have H:S.card=N+1:=by dsimp only[N];omega
  let g:=S.orderIsoOfFin H
  let t:=fun i:ℕ=> if hi:i≤N then ((g ⟨i,by omega⟩:S):ℝ) else b
  let e:=fun i=>g.symm ⟨f i,incl i⟩
  have tv(i:ℕ)(hi:i≤N):t i=(g ⟨i,by omega⟩:S).val:=by simp [t,hi]
  have ret(i:Fin (N+1)):t i=(g i).val:=tv _ (by omega)
  have am:0≤N:=Nat.zero_le _
  refine ⟨N,t,e,?_,?_,?_,?_,?_⟩
  · rw[tv 0 am]
    refine le_antisymm ?_ (cap _ (g _).property).1
    have X:g (0:Fin (N+1))≤g (g.symm ⟨a,ha⟩):=g.monotone (Fin.zero_le _)
    rw[OrderIso.apply_symm_apply] at X
    exact X
  · rw[tv N le_rfl]
    refine le_antisymm (cap _ (g _).property).2 ?_
    have X:g (g.symm ⟨b,hb⟩)≤g (Fin.last N):=g.monotone (Fin.le_last _)
    rw[OrderIso.apply_symm_apply] at X
    exact X
  · intro j hj;rw[tv j hj.le,tv (j+1) (by omega)]
    exact g.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j))
  · intro i hi;rw[tv i hi];exact (cap _ (g _).property).1
  · intro i;rw[ret];exact congrArg Subtype.val (g.apply_symm_apply ⟨f i,incl i⟩)
#print axioms sorted_cover
end KiwiLean.R007.BlockFourier.MacroBridge
