import KiwiLean.R404.Dec24NolinBlockCover
import KiwiLean.R404.TriangularArmTranslation

/-! Nolin's two-block recursion for the genuine 20:1 relaxed crossing.
The 120 is an explicit (deliberately nonoptimal) counting constant. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory
def prob (p:Set.Icc (0:ℝ) 1)(n:ℕ):ℝ:=(siteLaw p).real (core 0 0 n (20*n))

theorem measure_core_translate (p:Set.Icc (0:ℝ) 1)(x y:ℤ)(w h:ℕ):
    (siteLaw p).real (core x y w h)≤(siteLaw p).real (core 0 0 w h):=by
  let d:Site:=(x,y)
  have incl:core x y w h ⊆ shiftConfig d ⁻¹' core 0 0 w h:=by
    rintro ω ⟨a,b,ha,hb,P⟩
    refine ⟨-d+a,-d+b,?_,?_,P.add_left (-d) ?_⟩
    · change -x+a.1=0+1;omega
    · change -x+b.1=0+(w:ℤ)-1;omega
    · rintro z ⟨cl,xl,xu,yl,yu⟩
      refine ⟨?_,?_,?_,?_,?_⟩
      · change ω (d+(-d+z))=true
        rw [add_neg_cancel_left];exact cl
      · change 0< -x+z.1;omega
      · change -x+z.1<0+(w:ℤ);omega
      · change 0< -y+z.2;omega
      · change -y+z.2<0+(h:ℤ);omega
  refine (measureReal_mono incl).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have pp:=measurePreserving_shiftConfig p d
  have H:=Measure.le_map_apply (μ:=siteLaw p) pp.measurable.aemeasurable (core 0 0 w h)
  rwa [pp.map_eq] at H

private theorem rotated_le (p:Set.Icc (0:ℝ) 1)(x y:ℤ)(n:ℕ):
    (siteLaw p).real (orientConfig true false ⁻¹' core x y n (20*n))≤prob p n:=by
  refine le_trans ?_ (measure_core_translate p x y n (20*n))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have pp:=measurePreserving_orientConfig true false p
  have H:=Measure.le_map_apply (μ:=siteLaw p) pp.measurable.aemeasurable (core x y n (20*n))
  rwa [pp.map_eq] at H

theorem tall_price (p:Set.Icc (0:ℝ) 1)(x:ℤ){n H:ℕ}(np:2≤n)(hh:H≤40*n):
    (siteLaw p).real (core x 0 n H)≤120*prob p n:=by
  have land (j:Fin 40):(siteLaw p).real (lands x n j)≤3*prob p n:=by
    unfold lands
    dsimp only
    have hu:=measureReal_union_le (μ:=siteLaw p)
      (core x ((j.val:ℤ)*n-2*n) n (20*n))
      (orientConfig true false ⁻¹' core ((j.val:ℤ)*n-2*n) x n (20*n))
    calc _ ≤ _ := measureReal_union_le _ _
         _ ≤ _ :=add_le_add (hu.trans (add_le_add (measure_core_translate p ..) (rotated_le p ..))) (rotated_le p ..)
         _ = _ := by change (prob p n+prob p n)+prob p n=3*prob p n;ring
  calc _ ≤ _ :=measureReal_mono (tall_covered (x:=x) np hh)
       _ ≤ _ :=measureReal_iUnion_fintype_le _
       _ ≤ ∑_j:Fin 40,3*prob p n:=Finset.sum_le_sum (fun j _=>land j)
       _ = _ := by simp;ring

theorem double_price (p:Set.Icc (0:ℝ) 1){n:ℕ}(np:2≤n):
    prob p (2*n)≤14400*(prob p n)^2:=by
  change (siteLaw p).real (core 0 0 (2*n) (20*(2*n))) ≤ 14400*(prob p n)^2
  have H:=split_core p (h:=20*(2*n)) np
  have Z:20*(2*n)≤40*n:=by omega
  calc _ ≤ _ := H
       _ ≤ _ :=mul_le_mul (tall_price p 0 np Z) (tall_price p (n:ℤ) np Z)
         measureReal_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)
       _ = _ := by ring

/-- All sizes between two dyadic scales, not only exact powers of two. -/
theorem between_price (p:Set.Icc (0:ℝ) 1){l n:ℕ}(lp:2≤l)(lo:l≤n)(hi:n≤2*l):
    prob p n ≤120*prob p l:=by
  have inc : core 0 0 n (20*n) ⊆ core 0 0 l (20*n) := core_subslab lp le_rfl (by omega) le_rfl
  exact (measureReal_mono inc).trans (tall_price p 0 lp (by omega))

#print axioms double_price
#print axioms between_price
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
end
