import KiwiLean.R404.TriangularPivotalColorSwap
import KiwiLean.R404.TriangularCylinderBK

/-!
# The annular three-arm bound from two colors of the one-arm bound

Separate the single white path from the paired black paths by
Harris. The two black witnesses are disjoint, so BK applies to
the flipped law. Nothing about three-arm exponents is assumed.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398 MeasureTheory Set Real
open scoped Classical
noncomputable section

private theorem repeat_read {E : Set Config} {U : Set Site} (h : ReadsColors U E) (n : ℕ) :
    ReadsColors U (repeatedColorOccurrence E n) := by
  have move {a b : Config} (ab : Set.EqOn a b U)
      (ha : a ∈ repeatedColorOccurrence E n) : b ∈ repeatedColorOccurrence E n := by
    obtain ⟨W,disj,suff⟩ := ha
    refine ⟨W,disj,?_⟩
    intro i c eq
    let d : Config := fun x => if x ∈ U then c x else a x
    have du : Set.EqOn d c U := by intro x hx; simp [d,hx]
    apply (h du).mp
    apply suff i
    intro x hx
    by_cases inU : x ∈ U
    · simp [d,inU,eq hx,ab inU]
    simp [d,inU]
  intro a b ab
  exact ⟨move ab,move ab.symm⟩

private theorem flipped_pair_bound (p : Icc (0:ℝ) 1) {E : Set Config} {U : Set Site}
    (fin : U.Finite) (read : ReadsColors U E) (inc : IncreasingColors E) :
    (siteLaw p).real (E ∩ (flipColors ⁻¹' repeatedColorOccurrence E 2)) ≤
      (siteLaw p).real E * (siteLaw (unitInterval.symm p)).real E ^ 2 := by
  let B := flipColors ⁻¹' repeatedColorOccurrence E 2
  have r := repeat_read read 2
  have rb : ReadsColors U B := by
    intro a b ab
    apply r (ω := flipColors a) (ω' := flipColors b)
    intro x hx
    exact congrArg Bool.not (ab hx)
  have ib : IncreasingColors Bᶜ := by
    intro a b hb ab ha
    apply hb
    apply inc.repeatedColorOccurrence 2 (old := flipColors b) (new := flipColors a) ha
    intro x hx
    change (!a x) = true at hx
    change (!b x) = true
    by_cases t : b x = true
    · have h := ab x t
      simp [h] at hx
    simp [Bool.eq_false_iff.mpr t]
  have neg := siteLaw_bad_of_increasing_condition p fin fin read rb.compl inc ib
  rw [compl_compl] at neg
  have bk : (siteLaw p).real B ≤ (siteLaw (unitInterval.symm p)).real E ^ 2 := by
    unfold B
    rw [← map_measureReal_apply measurable_flipColors (r.measurableSet fin),
      (measurePreserving_flipColors p).map_eq]
    exact siteLaw_BK_repeated _ fin read inc 2
  exact neg.trans (mul_le_mul_of_nonneg_left bk measureReal_nonneg)

private theorem annulus_inc (x : Site) (s t : ℕ) :
    IncreasingColors {ω | OpenAnnulus ω x s t} := by
  rintro ω ν ⟨a,b,ha,hb,w⟩ inc
  refine ⟨a,b,ha,hb,w.mono ?_⟩
  intro q h
  exact ⟨inc q h.1,h.2⟩

theorem three_cost (p : Icc (0:ℝ) 1) (x : Site) (s t : ℕ) :
    (siteLaw p).real {ω | ThreeAnnulus ω x s t} ≤
      (siteLaw p).real {ω | OpenAnnulus ω 0 s t} *
        (siteLaw (unitInterval.symm p)).real {ω | OpenAnnulus ω 0 s t} ^ 2 := by
  let E := {ω | OpenAnnulus ω x s t}
  have sub : {ω | ThreeAnnulus ω x s t} ⊆ E ∩ (flipColors ⁻¹' repeatedColorOccurrence E 2) := by
    rintro ω ⟨W⟩
    have near (i : Unit ⊕ Fin 2) : latticeDist x (W.source i) = s := by
      have l : latticeDist x (W.source i) ≤ s := W.starts i
      have u : ¬ latticeDist x (W.source i) ≤ s-1 :=
        (W.colored i (W.walk i).1).1.2
      omega
    constructor
    · let i : Unit ⊕ Fin 2 := Sum.inl ()
      refine ⟨_,_,near i,W.ends i,(W.walk i).mono ?_⟩
      intro q hq
      obtain ⟨⟨white,out⟩,inside⟩ := W.colored i hq
      exact ⟨white,inside,out⟩
    refine ⟨fun i => W.region (Sum.inr i),?_,?_⟩
    · exact fun i j ne => W.disjoint (fun h => ne (Sum.inr.inj h))
    intro i ν eq
    let j : Unit ⊕ Fin 2 := Sum.inr i
    refine ⟨_,_,near j,W.ends j,(W.walk j).mono ?_⟩
    intro q hq
    obtain ⟨⟨black,out⟩,inside⟩ := W.colored j hq
    change ω q = false at black
    refine ⟨?_,inside,out⟩
    change ν q = true
    rw [eq hq]
    simp only [flipColors,black,Bool.not_false]
  have h := flipped_pair_bound p
    ((finite_boxAround x t).subset inter_subset_left)
    (reads_openAnnulus x s t).asColors (annulus_inc x s t)
  exact ((measureReal_mono sub).trans h).trans
    (mul_le_mul (annulus_at_le_origin p x s t)
      (pow_le_pow_left₀ measureReal_nonneg (annulus_at_le_origin _ x s t) 2)
      (sq_nonneg _) measureReal_nonneg)

end
end KiwiLean.R404.Triangular.Pivotal
