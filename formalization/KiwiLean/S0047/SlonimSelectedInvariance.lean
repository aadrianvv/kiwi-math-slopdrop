import KiwiLean.S0047.SlonimSelectedBlocks
/-! The selected allocation space is an actual symmetric-group subrepresentation,
not a family of supports depending on a particular diagonal relabeling. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl

private lemma swap_move {n : ℕ} (g : Equiv.Perm (Fin n)) (i k : Fin n) :
    (Equiv.swap (g i) (g k))*g=g*(Equiv.swap i k) := by
  apply Equiv.ext; intro a
  change Equiv.swap (g i) (g k) (g a)=g (Equiv.swap i k a)
  by_cases h : a=i
  · subst a; simp
  by_cases h' : a=k
  · subst a; simp
  rw [Equiv.swap_apply_of_ne_of_ne (fun he => h (g.injective he)) (fun he => h' (g.injective he)),
    Equiv.swap_apply_of_ne_of_ne h h']

private lemma local_move (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) (i k) (x : TSpace m) :
    (tabloidOrbit m).toRepresentation (Equiv.swap (g i) (g k)) ((tabloidOrbit m).toRepresentation g x) =
      (tabloidOrbit m).toRepresentation g ((tabloidOrbit m).toRepresentation (Equiv.swap i k) x) := by
  rw [←Module.End.mul_apply,←map_mul,swap_move,map_mul,Module.End.mul_apply]

theorem lowTop_move {m j : ℕ} (u : Fin j ↪ Fin (staircase m).card) (g : Equiv.Perm (Fin (staircase m).card))
    (x : TSpace m) (hx : x∈lowTop u) : (tabloidOrbit m).toRepresentation g x ∈ lowTop (u.trans g.toEmbedding) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,k,hi,he⟩ := hx
    refine Submodule.subset_span ⟨i,k,hi,?_⟩
    exact (local_move m g (u i) (u k) x).trans (congrArg ((tabloidOrbit m).toRepresentation g) he)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

lemma orbitColorWord_move (m : ℕ) (g k : Equiv.Perm (Fin (staircase m).card)) :
    orbitColorWord m k ∘ g=orbitColorWord m (g⁻¹*k) := by funext i; simp [orbitColorWord]

lemma color_move (m : ℕ) (g k : Equiv.Perm (Fin (staircase m).card)) (i) :
    color m (g⁻¹*k) (g.symm i)=color m k i := by
  have E : (g⁻¹*k).symm (g.symm i)=k.symm i := by
    change ((g⁻¹*k)⁻¹ : Equiv.Perm _) (g.symm i)=k.symm i
    rw [mul_inv_rev,inv_inv,Equiv.Perm.mul_apply,Equiv.apply_symm_apply]; rfl
  apply Fin.ext; change ((stairTableau m) ((g⁻¹*k).symm (g.symm i))).val.1=_
  rw [E]; rfl

theorem selectedAtom_move {m j : ℕ} (g : Equiv.Perm (Fin (staircase m).card)) (x : TSpace m) (hx : selectedAtom m j x) :
    selectedAtom m j ((tabloidOrbit m).toRepresentation g x) := by
  obtain ⟨B,T,u,hu,hX,hA,hL⟩ := hx
  refine ⟨g.symm ⁻¹' B,g.symm ⁻¹' T,u.trans g.toEmbedding,?_,?_,?_,?_⟩
  · rintro a ⟨i,rfl⟩
    change g.symm (g (u i))∈B
    rw [Equiv.symm_apply_apply]; exact hu (Set.mem_range_self i)
  · intro k hk i
    change x.val (orbitColorWord m k ∘ g)≠0 at hk
    rw [orbitColorWord_move] at hk
    have H := hX (g⁻¹*k) hk (g.symm i)
    rw [color_move] at H
    exact H
  · intro i k hi
    rw [show (u.trans g.toEmbedding) i=g (u i) from rfl,show (u.trans g.toEmbedding) k=g (u k) from rfl,
      local_move,hA i k hi,map_neg]
  · intro v hv
    let l := v.trans g.symm.toEmbedding
    have hl : Set.range l⊆T := by rintro _ ⟨i,rfl⟩; exact hv (Set.mem_range_self i)
    have E : l.trans g.toEmbedding=v := by apply Function.Embedding.ext; intro i; exact g.apply_symm_apply (v i)
    exact E ▸ lowTop_move l g x (hL l hl)

def selectedRep (m j : ℕ) : Subrepresentation (tabloidOrbit m).toRepresentation where
  toSubmodule := selectedSpace m j
  apply_mem_toSubmodule g x hx := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (selectedAtom_move g x hx)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

#print axioms selectedAtom_move
#print axioms selectedRep
end
end KiwiLean.S0047.Slonim
