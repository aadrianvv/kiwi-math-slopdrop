import KiwiLean.S0047.NarrowSelectedContraction
import KiwiLean.S0047.NarrowProjectedTabloid
import KiwiLean.S0047.NarrowLocalAlternation
/-! Projected product weights supply a true doubly signed cyclic atom after antisymmetrization on a single target column. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl
open scoped Classical
private lemma swap_commutes_of_fixed {n : ℕ} (g : Equiv.Perm (Fin n)) {a b : Fin n} (ha : g a=a) (hb : g b=b) :
    Equiv.swap a b*g=g*Equiv.swap a b := by
  apply Equiv.ext; intro z; change Equiv.swap a b (g z)=g (Equiv.swap a b z)
  by_cases e : z=a
  · subst z; simp [ha,hb]
  by_cases e' : z=b
  · subst z; simp [ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => e (g.injective (h.trans ha.symm))) (fun h => e' (g.injective (h.trans hb.symm))),Equiv.swap_apply_of_ne_of_ne e e']

theorem double_of_projected_narrow {m j : ℕ} {μ : YoungDiagram}
    (t : Tableau (staircase m).card μ) (s : Tableau (staircase m).card μ.transpose)
    (L : Fin (μ.transpose.colLen 0)→Fin ((staircase m).colLen 0)→ℂ)
    (N : Fin (staircase m).card→Fin ((staircase m).colLen 0)→ℝ) (u : Fin j ↪ Fin (staircase m).card)
    (T : Set (Fin (staircase m).card)) (hsep : Disjoint (Set.range u) T) (k : ℕ) (hcol : ∀ a,(s (u a)).val.2=k)
    (hs : ∀ g i, N i (orbitColorWord m g i)≠0 → (i∈Set.range u → m≤(color m g i).val+j) ∧ (i∉T → j≤(color m g i).val))
    (hc : ∀ v : Fin j ↪ Fin (staircase m).card, Set.range v⊆T → ∃ a b, a≠b ∧ N (v a)=N (v b))
    (hp : dotProduct (wordMap L (polytabloid s)) (projectedPure m N).val≠0) : ∀ p : Bool, HasSignedCyclic t p := by
  classical
  let B := Set.range u; let H := localGroup B; let y := projectedPure m N
  let x := localAnti (tabloidOrbit m).toRepresentation H y
  have HB : H≤columnGroup s := localGroup_le_column _ k (by rintro i ⟨a,rfl⟩; exact hcol a)
  have real : star x.val=x.val := by rw [show x.val=localAnti (wordRep _ _) H y.val from localAnti_coe _ _,localAnti_real _ _ (projectedPure_real _)]
  have pair : dotProduct (wordMap L (polytabloid s)) x.val≠0 := by
    rw [show x.val=localAnti (wordRep _ _) H y.val from localAnti_coe _ _,localAnti_flag _ _ _ HB]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hp
  refine double_of_selected_contraction (j:=j) t s L x ?_ real pair
  apply Submodule.subset_span; refine ⟨B,T,u,(fun _ h=>h),?_,?_,?_⟩
  · intro l hl i
    let := Fintype.ofFinite H
    have E : x.val (orbitColorWord m l)=∑ g:H,signC g.val*y.val (orbitColorWord m l ∘ g.val) := by
      change (localAnti (tabloidOrbit m).toRepresentation H y).val _=_
      simp only [localAnti,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]; rfl
    obtain ⟨g,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (E ▸ hl)
    have hy : y.val (orbitColorWord m l ∘ g.val)≠0 := right_ne_zero_of_mul hz
    rw [orbitColorWord_move] at hy
    have h := hs (g.val⁻¹*l) (g.val.symm i) (projectedPure_nonzero_term _ _ hy _)
    rw [color_move] at h
    have hb : g.val.symm i∈B ↔ i∈B := localGroup_preserves (g⁻¹) i
    refine ⟨fun hi => h.1 (hb.mpr hi),fun hi => h.2 ?_⟩
    by_cases ib : i∈B
    · exact Set.disjoint_left.mp hsep (hb.mpr ib)
    · change (g⁻¹:H).val i∉T; rw [(g⁻¹).property i ib]; exact hi
  · intro a b hab
    let z := Equiv.swap (u a) (u b)
    have hz : z∈H := localGroup_swap (Set.mem_range_self a) (Set.mem_range_self b)
    have alt := localAnti_eigen (tabloidOrbit m).toRepresentation H y ⟨z,hz⟩
    have he : signC z= -1 := by simp [z,signC_def,Equiv.Perm.sign_swap (fun e => hab (u.injective e))]
    exact alt.trans (by change signC z • x= -x; rw [he];apply Subtype.ext;funext w;change (-1:ℂ)*x.val w= -(x.val w);ring)
  · intro v hv; obtain ⟨a,b,hab,hN⟩ := hc v hv
    apply Submodule.subset_span; refine ⟨a,b,hab,?_⟩
    have hfix (g : H) (i : Fin j) : g.val (v i)=v i := g.property (v i) (fun ib => Set.disjoint_left.mp hsep ib (hv (Set.mem_range_self i)))
    rw [show x=localAnti (tabloidOrbit m).toRepresentation H y from rfl,localAnti_commutes _ _ _ _ (fun g => swap_commutes_of_fixed _ (hfix g a) (hfix g b)),projectedPure_swap _ hN]
#print axioms double_of_projected_narrow
end
end KiwiLean.S0047.Slonim
