module

public import KiwiLean.SpeyerP2bcSupport.P2cCubicRootCases

@[expose] public section
namespace KiwiLean.Speyer
open Polynomial Set Matroid
open scoped Classical BigOperators Polynomial

theorem actual_cubic_numerator {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (hn : 0 < L.length) (hnd : L.Nodup)
    (he : M.IsNonloop e) (hC : M.coloops = ∅)
    (hground : {x | x ∈ L} = M.E \ {e})
    (x : Fin L.length → ℝ) (w : ℝ) (d : ℕ) :
    ∃ j, ∃ hj : 0 < j, ∃ hjn : j ≤ L.length,
      let q : Fin L.length := ⟨L.length-1,by omega⟩
      let p : Fin L.length := ⟨j-1,by omega⟩
      let b (i : Fin L.length) := rankJump (M ／ {e}) L i
      let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
      ((filteredRoots b x q).coeff 2 = (filteredRoots D x q).coeff 2 +
        (if j < L.length then x p*(filteredRoots D x q).coeff 1 else 0)) ∧
      ∀ k : Fin (L.length+1),
        let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i
        let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
        let h := (filteredRoots D x q).coeff 2
        let v := (filteredRoots D x q).coeff 1
        let A := (basisFactor b x).coeff d
        let Bprev := previousCoeff (basisFactor b x) d
        let t := x p
        let P := quotientProduct D x
        cubicNumerator B z (Fin.last L.length) d =
          P * (if k.val < j then t*(A-w*Bprev)*(h + if j < L.length then t*v else 0)
          else if k.val < L.length then w*(A-t*Bprev)*(h+w*v)
          else w*(A-t*Bprev)*(h + if j < L.length then x q*v else 0)) := by
  classical
  have heC : ¬ M.IsColoop e := by
    intro H
    have H' : e ∈ M.coloops := H
    rw [hC] at H'
    exact H'
  obtain ⟨j,hj,hjl,hJ,hDj,hmark,hold⟩ := actual_greedy_order_insertions M L he heC hground
  let q : Fin L.length := ⟨L.length-1,by omega⟩
  let p : Fin L.length := ⟨j-1,by omega⟩
  let b (i : Fin L.length) := rankJump (M ／ {e}) L i
  let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
  have hpval : p.val+1 = j := by dsimp [p]; omega
  have hqval : q.val+1 = L.length := by dsimp [q]; omega
  have hne : p ≠ q ↔ j < L.length := by
    constructor
    · intro h
      by_contra! hh
      apply h
      apply Fin.ext
      omega
    · intro h H
      have := congrArg Fin.val H
      omega
  have hdb : D = addBasisAt b p := by
    funext i
    by_cases h : i = p
    · subst i
      simpa [D,p,addBasisAt] using hDj
    · have hJ' := hJ i.val i.isLt
      have H : i.val+1 ≠ j := by
        intro hh
        apply h
        apply Fin.ext
        omega
      have HB : (i.val+1 != j) = true := by simpa using H
      simpa [D,b,addBasisAt,h,HB] using hJ'.symm
  have hp : b p = false := by
    simpa [b,hpval] using hJ p.val p.isLt
  have hq : b q = false := contracted_last_is_quotient M L q.isLt hqval hnd hground hC
  refine ⟨j,hj,hjl,?_⟩
  dsimp only
  have hh (u : ℝ) : (if p = q then 0 else u) = (if j < L.length then u else 0) := by
    by_cases H : j < L.length
    · simp [H,hne.mpr H]
    · have heq : p = q := by by_contra h; exact H (hne.mp h)
      simp [H,heq]
  constructor
  · change (filteredRoots b x q).coeff 2 = (filteredRoots D x q).coeff 2 + _
    have HT := deletion_filter_two b x p q hp
    rw [← hdb,hh] at HT
    exact HT
  intro k
  let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i
  let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
  have hz : ∀ i, z (k.succAbove i) = x i := @Fin.insertNth_apply_succAbove L.length (fun _ => ℝ) k w x
  have hzk : z k = w := @Fin.insertNth_apply_same L.length (fun _ => ℝ) k w x
  have hk : k.val ≤ L.length := by omega
  have hm : B k = decide (k.val < j) := hmark k.val hk
  have hOld (i : Fin L.length) :
      B (k.succAbove i) = if k.val < j then b i else D i := by
    simpa only [B,succAbove_position] using hold k.val hk i.val i.isLt
  obtain ⟨H1,H2,H3⟩ := cubic_root_cases b x p q hp hq k B z hz d
  change cubicNumerator B z (Fin.last L.length) d = _
  rw [← hdb] at H1 H2 H3
  by_cases H : k.val < j
  · have H' : k.val < L.length := by omega
    rw [ite_eq_left H,← succAbove_old_last hn k H']
    rw [H1 ⟨by simpa [H] using hm, fun i => by simpa [H] using hOld i⟩,hzk,hh]
  · have hm' : B k = false := by simpa [H] using hm
    have hold' (i : Fin L.length) : B (k.succAbove i) = D i := by simpa [H] using hOld i
    rw [ite_eq_right H]
    by_cases H' : k.val < L.length
    · have hpq : p ≠ q := hne.mpr (by omega)
      rw [ite_eq_left H',← succAbove_old_last hn k H',H2 ⟨hpq,hm',hold'⟩,hzk]
    · have kLast : k = Fin.last L.length := Fin.ext (by change k.val = L.length; omega)
      rw [ite_eq_right H',← kLast,H3 ⟨hm',hold'⟩,hzk,hh]

#print axioms actual_cubic_numerator
end KiwiLean.Speyer
