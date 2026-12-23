import KiwiLean.S0047.SlonimSelectedBlocks
import OAI.RepresentationTheory.UniversalSquare.Specht.FlagColumns
/-! Project a product of local letter weights onto just the physical content of a staircase tabloid. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl OAI.Saxl.FlagColumns
open scoped Classical

lemma supported_mem_orbit {n d : ℕ} (a : Fin n→Fin d) (y : WordSpace n d)
    (hy : ∀ w,¬wordOrbit a w→y w=0) : y∈cyclic (wordRep n d) (Pi.single a (1:ℂ)) := by
  have E : y=∑ w,y w • (Pi.single w 1 : WordSpace n d) := by funext w; simp [Pi.single_apply]
  rw [E]; apply Submodule.sum_mem; intro w _
  by_cases h : wordOrbit a w
  · obtain ⟨g,rfl⟩ := h
    apply Submodule.smul_mem
    have H := (cyclic (wordRep n d) (Pi.single a (1:ℂ))).apply_mem_toSubmodule g⁻¹ (mem_cyclic _ _)
    simpa only [wordRep_single,inv_inv] using H
  · rw [hy w h,zero_smul]; exact Submodule.zero_mem _

def projectedTabloid (m : ℕ) (y : WordSpace (staircase m).card ((staircase m).colLen 0)) : TSpace m := by
  let a := repeatedTarget m
  refine ⟨orbitProjection a y,supported_mem_orbit a _ (fun w h => ?_)⟩
  change (if wordOrbit a w then y w else 0)=_; rw [ite_eq_right h]

def projectedPure (m : ℕ) (N : Fin (staircase m).card→Fin ((staircase m).colLen 0)→ℝ) : TSpace m :=
  projectedTabloid m (pure fun i a => (N i a:ℂ))

lemma projectedPure_apply {m : ℕ} (N : Fin (staircase m).card→Fin ((staircase m).colLen 0)→ℝ) (w) :
    (projectedPure m N).val w = if wordOrbit (repeatedTarget m) w then ((∏ i,N i (w i):ℝ):ℂ) else 0 := by
  change (if _ then ∏ i,(N i (w i):ℂ) else 0)=_; push_cast; rfl
lemma projectedPure_true {m : ℕ} (N : Fin (staircase m).card→Fin ((staircase m).colLen 0)→ℝ) (g) :
    (projectedPure m N).val (orbitColorWord m g)=((∏ i,N i (orbitColorWord m g i):ℝ):ℂ) := by
  rw [projectedPure_apply,ite_eq_left ⟨g⁻¹,rfl⟩]
lemma projectedPure_real {m : ℕ} (N : Fin (staircase m).card→Fin ((staircase m).colLen 0)→ℝ) :
    star (projectedPure m N).val=(projectedPure m N).val := by
  funext w; simp only [Pi.star_apply,projectedPure_apply]; split_ifs <;> simp
lemma projectedPure_swap {m : ℕ} (N : Fin (staircase m).card→Fin ((staircase m).colLen 0)→ℝ) {a b : Fin (staircase m).card}
    (hab : N a=N b) : (tabloidOrbit m).toRepresentation (Equiv.swap a b) (projectedPure m N)=projectedPure m N := by
  let g := Equiv.swap a b
  have h (i) : N (g i)=N i := by
    by_cases ha : i=a
    · subst i; exact (congrArg N (Equiv.swap_apply_left a b)).trans hab.symm
    by_cases hb : i=b
    · subst i; exact (congrArg N (Equiv.swap_apply_right a b)).trans hab
    exact congrArg N (Equiv.swap_apply_of_ne_of_ne ha hb)
  apply Subtype.ext; funext w; change (projectedPure m N).val (w ∘ g)=_
  rw [projectedPure_apply,projectedPure_apply,wordOrbit_perm]; split_ifs
  · apply congrArg (fun z:ℝ => (z:ℂ)); calc
      _ = ∏ i,N (g i) (w (g i)) := Finset.prod_congr rfl fun i _ => congrFun (h i).symm _
      _ = _ := Equiv.prod_comp g (fun i=>N i (w i))
  · rfl
lemma projectedPure_nonzero_term {m : ℕ} (N : Fin (staircase m).card→Fin ((staircase m).colLen 0)→ℝ) (g)
    (hw : (projectedPure m N).val (orbitColorWord m g)≠0) (i) : N i (orbitColorWord m g i)≠0 := by
  intro h; apply hw; rw [projectedPure_true,Finset.prod_eq_zero (Finset.mem_univ i) h]; simp
#print axioms projectedPure_swap
#print axioms projectedPure_nonzero_term
end
end KiwiLean.S0047.Slonim
