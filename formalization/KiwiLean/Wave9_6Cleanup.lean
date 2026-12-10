module

public import KiwiLean.Wave9_6Interface
public import KiwiLean.Wave9_6Witness
import Mathlib.Tactic.Ring

/-! Remove high missing-degree vertices and recover the required marked walk. -/
public section
namespace KiwiLean.Wave9_6

open Finset

/-- The asymptotic matching requirement for reduced graphs with a local
missing-neighbour bound. -/
@[expose] def LocalMatchingAsymptotic : Prop :=
  ∀ h : ℕ, 0 < h → ∃ D L : ℕ, 0 < D ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (G : ColourGraph I) (b : ℕ),
      G.HasMissingBound b → L ≤ Fintype.card I → D*b ≤ Fintype.card I →
      ∃ C E M, EligiblePair G C E ∧ IsMatching (componentUnion G C E) M ∧
        Fintype.card I ≤ 3*M.card + Fintype.card I/h

private theorem missing_card_eq_sum {I : Type} [Fintype I] [DecidableEq I]
    (G : ColourGraph I) :
    (univ.offDiag.filter (fun p : I×I => G.colour p.1 p.2 = none)).card =
      ∑ i : I, (G.missing i).card := by
  let S := univ.offDiag.filter (fun p : I×I => G.colour p.1 p.2 = none)
  rw [show (univ.offDiag.filter (fun p : I×I => G.colour p.1 p.2 = none)) = S from rfl,
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  let emb : I ↪ I×I := ⟨fun j => (i,j), fun _ _ he => congrArg Prod.snd he⟩
  rw [← card_map emb]
  congr 1
  ext ⟨j,k⟩
  constructor
  · intro h
    obtain ⟨hs,hj⟩ := mem_filter.mp h
    have hk := mem_offDiag.mp (mem_filter.mp hs).1
    have hc := (mem_filter.mp hs).2
    change j = i at hj
    subst j
    exact mem_map.mpr ⟨k,by simpa [ColourGraph.missing,eq_comm] using And.intro hk.2.2 hc,rfl⟩
  · intro h
    obtain ⟨k',hk',heq⟩ := mem_map.mp h
    obtain rfl : i = j := congrArg Prod.fst heq
    obtain rfl : k' = k := congrArg Prod.snd heq
    have hmiss := (mem_filter.mp hk').2
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hmiss.1.symm⟩,hmiss.2⟩,rfl⟩

private theorem high_degree_card_bound {I : Type} [Fintype I] [DecidableEq I]
    (G : ColourGraph I) (J : ℕ) (hJ : 0 < J)
    (hm : ((univ.offDiag.filter fun p : I×I => G.colour p.1 p.2=none).card : ℝ) ≤
      (1/(J:ℝ)^2)*(Fintype.card I)^2) :
    (univ.filter fun i => Fintype.card I / J < (G.missing i).card).card ≤ Fintype.card I / J := by
  let r := Fintype.card I
  let b := r/J
  let H := univ.filter fun i => b < (G.missing i).card
  have hdeg : H.card*(b+1) ≤ ∑ i : I, (G.missing i).card := by
    calc
      H.card*(b+1) = ∑ _i ∈ H, (b+1) := by simp
      _ ≤ ∑ i ∈ H, (G.missing i).card :=
        sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ ≤ ∑ i : I, (G.missing i).card := sum_le_sum_of_subset (subset_univ _)
  have hmul : (∑ i : I, (G.missing i).card)*J^2 ≤ r^2 := by
    rw [← missing_card_eq_sum G]
    have hJR : (0:ℝ) < J := Nat.cast_pos.mpr hJ
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hJR)] at hm
    exact_mod_cast hm
  by_contra! hh
  change b < H.card at hh
  have hb : r < (b+1)*J := (Nat.div_lt_iff_lt_mul hJ).mp (Nat.lt_succ_self b)
  have hsq := pow_lt_pow_left₀ hb (by omega : 0 ≤ r) (by decide : 2 ≠ 0)
  rw [mul_pow] at hsq
  have hsum : (b+1)^2 ≤ ∑ i : I, (G.missing i).card := by
    rw [pow_two]
    exact (Nat.mul_le_mul_right (b+1) hh).trans hdeg
  exact (not_lt_of_ge ((Nat.mul_le_mul_right (J^2) hsum).trans hmul)) hsq

/-- Cleanup transfers the local-degree matching theorem to the globally
almost-complete reduced graphs used by the regularity argument. -/
theorem reduced_walk_of_local_matching (hmatch : LocalMatchingAsymptotic) : ReducedWalkTheorem := by
  intro h hh
  obtain ⟨D,L,hD,matchOn⟩ := hmatch (2*h) (by omega)
  let J := 2*(D+h+1)
  have hJ : 0 < J := by dsimp [J]; omega
  have hD' : D+1 ≤ J := by dsimp [J]; omega
  have hH' : 2*h ≤ J := by dsimp [J]; omega
  have hJ2 : 2 ≤ J := by dsimp [J]; omega
  refine ⟨1/(J:ℝ)^2,2*L,reducedWitnessBound,one_div_pos.mpr (sq_pos_of_pos (by exact_mod_cast hJ)),?_⟩
  intro I _ _ red sym diag hl hm
  let G : ColourGraph I := ⟨red,sym,diag⟩
  let r := Fintype.card I
  let b := r/J
  let K := {i : I // (G.missing i).card ≤ b}
  let H := univ.filter fun i => b < (G.missing i).card
  let t := Fintype.card K
  let F : ColourGraph K := ⟨fun x y => red x.val y.val,fun x y => sym x.val y.val,
    fun x => diag x.val⟩
  have hb : H.card ≤ b := high_degree_card_bound G J hJ hm
  have hbr : b*J ≤ r := Nat.div_mul_le_self _ _
  have subcard : Fintype.card {i : I // b < (G.missing i).card} = H.card := Fintype.card_subtype _
  have ht : t = r-H.card := by
    change Fintype.card K = _
    simpa only [K,not_lt,subcard] using
      (Fintype.card_subtype_compl (fun i : I => b < (G.missing i).card))
  have marked : H.card+t = r := by have := H.card_le_univ; omega
  have htr : t ≤ r := by omega
  have hLt : L ≤ t := by
    have b2 := (Nat.mul_le_mul_left b hJ2).trans hbr
    omega
  have hDt : D*b ≤ t := by
    have bD := (Nat.mul_le_mul_left b hD').trans hbr
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm b D] at bD
    omega
  have missing : F.HasMissingBound b := by
    intro i
    let emb : K ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    have sub : (F.missing i).map emb ⊆ G.missing i.val := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
      obtain ⟨hne,hcol⟩ := (mem_filter.mp hk).2
      refine mem_filter.mpr ⟨mem_univ _,?_,hcol⟩
      exact fun eq => hne (Subtype.ext eq)
    exact (((card_map emb).symm.trans_le (card_le_card sub)).trans i.property)
  obtain ⟨C,E,M,hce,hM,hlarge⟩ := matchOn K F b missing hLt hDt
  obtain ⟨k,hk,ho,hB,w,col,marks,hmarks,step,changes,disj,_⟩ := reduced_odd_witness hce hM
  have hB' : k ≤ reducedWitnessBound r := hB.trans (by
    unfold reducedWitnessBound
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 htr)
      (Nat.mul_le_mul (Nat.mul_le_mul htr htr)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htr) 2)))
  let walk : MarkedOddWalk red k := {
    pos := hk
    odd := ho
    vertex := fun i => (w i).val
    colour := col
    step := step
    changes := changes
    marks := marks
    separate := by
      intro i hi j hj hne
      let emb : K ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
      simpa [emb,ends] using (disjoint_map emb).mpr (disj i hi j hj hne) }
  refine ⟨k,hB',walk,?_⟩
  change r ≤ 3*marks.card + r/h
  rw [hmarks]
  change t ≤ 3*M.card + t/(2*h) at hlarge
  have hsmall : H.card ≤ r/(2*h) := (Nat.le_div_iff_mul_le (by omega)).mpr
    ((Nat.mul_le_mul_left H.card hH').trans ((Nat.mul_le_mul_right J hb).trans hbr))
  have herr : t/(2*h) ≤ r/(2*h) := Nat.div_le_div_right htr
  have hsum : 2*(r/(2*h)) ≤ r/h := (Nat.le_div_iff_mul_le hh).mpr (by
    rw [show 2*(r/(2*h))*h=(r/(2*h))*(2*h) by ring]
    exact Nat.div_mul_le_self _ _)
  omega

#print axioms reduced_walk_of_local_matching

end KiwiLean.Wave9_6
