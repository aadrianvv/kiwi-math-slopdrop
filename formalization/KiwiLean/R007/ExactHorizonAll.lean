import KiwiLean.R007.ExactHorizonClip
/-! Change a genuinely independent terminal packet of geometric letters.
The occupation-tail bill is paid ONCE across all tested cuts and both
wings; the small-Chernoff term uses the actual number of added letters,
rather than the length of the entire original Durfee square. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal NNReal Classical

def shellShift {m:ℕ} (w:Fin m→ℝ) (z:Fin m→ℕ×ℕ):ℝ :=
  ∑i, w i*((((z i).2):ℝ)-((z i).1:ℝ))

theorem shell_cuts_price {m D:ℕ} (ν:Fin m→Measure ℕ) [∀i,IsProbabilityMeasure (ν i)]
    (w:Fin D→Fin m→ℝ) (ww:∀k i,|w k i|≤1) {L:ℕ}(lp:0<L)
    {r t:ℝ} (tail:∀i,(ν i).real (Ici L)≤r)(pt:0≤t)(small:t≤1/4) (u:ℝ):
    (shellLaw ν).real {z|∃k, u≤|shellShift (w k) z|} ≤
      2*m*r+2*D*exp (-t*(u/L)+t^2*m) :=by
  let μ:=shellLaw ν
  let bad:Set (Fin m→ℕ×ℕ):={z|∃i:Fin m,L≤(z i).1 ∨ L≤(z i).2}
  let g (k:Fin D) (z:Fin m→ℕ×ℕ):=∑i,cletter L (w k i) (z i)
  let A (k:Fin D):Set (Fin m→ℕ×ℕ):={z|u/L≤|g k z|}
  let bill:=exp (-t*(u/L)+t^2*m)
  have pl:0<(L:ℝ):=by exact_mod_cast lp
  have E(k:Fin D):μ.real (A k) ≤ 2*bill:=by
    let B:Set (Fin m→ℕ×ℕ):={z|u/L≤g k z}
    let C:Set (Fin m→ℕ×ℕ):={z|u/L≤∑i,cletter L (-w k i) (z i)}
    have AC:A k=B∪C:=by
      ext z;simp only [A,B,C,Set.mem_union,Set.mem_ofPred_eq,le_abs,g,cletter,neg_mul,sum_neg_distrib]
    rw [AC]
    have b:=clip_mgf ν L (w k) (ww k) pt small (u/L)
    have c:=clip_mgf ν L (fun i=>-w k i) (fun i=>(abs_neg _).le.trans (ww k i)) pt small (u/L)
    exact (measureReal_union_le _ _).trans ((add_le_add b c).trans_eq (by ring))
  have U:{z|∃k,u≤|shellShift (w k) z|} ⊆ bad ∪ ⋃k,A k:=by
    rintro z ⟨k,hk⟩
    by_cases h:z∈bad
    · exact Or.inl h
    · apply Or.inr;apply mem_iUnion.mpr;refine ⟨k,?_⟩
      have c(j:Fin m):=(not_or.mp (show ¬(L≤(z j).1 ∨ L≤(z j).2) from fun e=>h ⟨j,e⟩))
      have eq:g k z=shellShift (w k) z /L:=by
        unfold g shellShift;rw [sum_div]
        apply sum_congr rfl;intro i _
        simp only [cletter,clip,min_eq_right (le_of_not_ge (c i).1),min_eq_right (le_of_not_ge (c i).2)]
        ring
      change u/L≤|g k z|
      rw [eq,abs_div,abs_of_pos pl]
      exact div_le_div_of_nonneg_right hk pl.le
  apply ((measureReal_mono (μ:=μ) U).trans (measureReal_union_le _ _)).trans
  refine add_le_add (shell_bad_price ν L tail) ((measureReal_iUnion_fintype_le A).trans ?_)
  apply (sum_le_sum (fun k _=>E k)).trans_eq
  simp [bill];ring

#print axioms shell_cuts_price
end KiwiLean.R007.BlockFourier.Temperature
