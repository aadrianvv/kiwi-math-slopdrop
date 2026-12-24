import KiwiLean.S0047.SlonimSelectedBlocks
import OAI.RepresentationTheory.Saxl.DominatedQuotient
/-! Genuine local Specht labels establish the compatible-allocation test:
a top diagram of height <j is a quotient of <j-color words and the chosen
bottom polytabloid is alternating along any j positions of its first column. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl

private lemma single_fixed {a d : ℕ} (w : Fin a→Fin d) (i k : Fin a) (h : w i=w k) :
    wordRep a d (Equiv.swap i k) (Pi.single w 1)=Pi.single w 1 := by
  classical
  have he : w ∘ Equiv.swap i k=w := by
    funext c
    by_cases hc : c=i
    · subst c; simpa only [Function.comp_apply,Equiv.swap_apply_left] using h.symm
    by_cases hd : c=k
    · subst c; simpa only [Function.comp_apply,Equiv.swap_apply_right] using h
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hc hd]
  rw [wordRep_single,Equiv.swap_inv,he]

/-- Every actual Specht with <j rows, inserted on the top label set by a
locally equivariant linear map, satisfies the span test on *each* j-subset. -/
theorem top_specht_low {m j a : ℕ} {η : YoungDiagram} (t : Tableau a η) (ht : η.colLen 0<j)
    (top : Fin a ↪ Fin (staircase m).card) (F : Specht t →ₗ[ℂ] TSpace m)
    (hF : ∀ i k, i≠k → ∀ v, (tabloidOrbit m).toRepresentation (Equiv.swap (top i) (top k)) (F v)=
      F (spechtRep t (Equiv.swap i k) v)) (z : Specht t)
    (u : Fin j ↪ Fin (staircase m).card) (hu : Set.range u ⊆ Set.range top) : F z∈lowTop u := by
  classical
  choose v hv using (fun i : Fin j => hu (Set.mem_range_self i))
  have vi : Function.Injective v := fun i k he => u.injective ((hv i).symm.trans ((congrArg top he).trans (hv k)))
  let S := spechtSub t
  have hS : ∀ x∈S.toSubmodule,star x∈S.toSubmodule := fun _ hx => cyclic_star _ (polytabloid_real t) hx
  let P := subrepProject S hS
  have one (w : Fin a→Fin (η.colLen 0)) : F (P (Pi.single w 1))∈lowTop u := by
    obtain ⟨i,k,hi,he⟩ : ∃ i k, i≠k ∧ w (v i)=w (v k) := by
      by_contra hn; push Not at hn
      have hh : Function.Injective (w ∘ v) := fun i k e => by by_contra hh; exact hn i k hh e
      have e := Fintype.card_le_of_injective (w ∘ v) hh
      simp only [Fintype.card_fin] at e; omega
    refine Submodule.subset_span ⟨i,k,hi,?_⟩
    rw [←hv i,←hv k,hF _ _ (fun h => hi (vi h))]
    have e := LinearMap.congr_fun (P.isIntertwining' (Equiv.swap (v i) (v k))) (Pi.single w 1)
    change P (wordRep a (η.colLen 0) (Equiv.swap (v i) (v k)) (Pi.single w 1)) =
      S.toRepresentation (Equiv.swap (v i) (v k)) (P (Pi.single w 1)) at e
    rw [single_fixed _ _ _ he] at e
    exact congrArg F e.symm
  have h := subrepProject_subtype S hS z
  have hz : z.val=∑ w, z.val w • (Pi.single w 1 : WordSpace a (η.colLen 0)) := by
    funext w; simp [Pi.single_apply]
  rw [←h,hz,map_sum,map_sum]
  apply Submodule.sum_mem; intro w _
  rw [map_smul,map_smul]; exact (lowTop u).smul_mem _ (one w)

def bottomColumn {a j : ℕ} {η : YoungDiagram} (t : Tableau a η) (h : j≤η.colLen 0) : Fin j ↪ Fin a where
  toFun i := t.symm ⟨(i.val,0),YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le i.isLt h)⟩
  inj' := by intro i k he; exact Fin.ext (congrArg (fun z : η.cells => z.val.1) (t.symm.injective he))

theorem bottom_specht_alt {m j a : ℕ} {η : YoungDiagram} (t : Tableau a η) (ht : j≤η.colLen 0)
    (bot : Fin a ↪ Fin (staircase m).card) (F : Specht t →ₗ[ℂ] TSpace m)
    (hF : ∀ i k, i≠k → ∀ v, (tabloidOrbit m).toRepresentation (Equiv.swap (bot i) (bot k)) (F v)=
      F (spechtRep t (Equiv.swap i k) v)) (i k : Fin j) (hi : i≠k) :
    (tabloidOrbit m).toRepresentation (Equiv.swap (bot (bottomColumn t ht i)) (bot (bottomColumn t ht k)))
      (F ⟨polytabloid t,mem_cyclic _ _⟩) = -F ⟨polytabloid t,mem_cyclic _ _⟩ := by
  let u := bottomColumn t ht
  have hcol (x : Fin j) : (t (u x)).val.2=0 := by
    have H : t (u x)=⟨(x.val,0),YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le x.isLt ht)⟩ := t.apply_symm_apply _
    exact congrArg (fun z : η.cells => z.val.2) H
  have hτ : Equiv.swap (u i) (u k) ∈ columnGroup t := by
    intro w
    by_cases he : w=u i
    · subst w; simp [hcol]
    by_cases he' : w=u k
    · subst w; simp [hcol]
    rw [Equiv.swap_apply_of_ne_of_ne he he']
  have hi' : u i≠u k := fun he => hi (u.injective he)
  rw [hF _ _ hi']
  have hp := polytabloid_alternating t ⟨_,hτ⟩
  have hs : signC (Equiv.swap (u i) (u k))= -1 := by simp [signC_def,Equiv.Perm.sign_swap hi']
  rw [hs,neg_one_smul] at hp
  exact (congrArg F (Subtype.ext hp)).trans (map_neg F _)

#print axioms top_specht_low
#print axioms bottom_specht_alt
end
end KiwiLean.S0047.Slonim
