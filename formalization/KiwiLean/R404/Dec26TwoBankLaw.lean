import KiwiLean.R404.Dec26TwoBankMeet
import KiwiLean.R404.TriangularReservoirArmMoments
import Mathlib.MeasureTheory.Measure.Real

/-! A same-field two-ended crossing law for arbitrary mixed yes/no patterns.
Both ranges vary; scalar input is needed only for a finite set of crossed pairs
of endpoints.  The law may be for either site color (one color at a time)
and any probability measure on the actual triangular site configurations. -/
namespace KiwiLean.R404.Triangular.Drive.BankMeet
open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section

def region (a b l h:ℤ)(c:Bool)(n:ℕ)(ω:Config):Set Site:=
  latticeAxisRectangle (a*n) (b*n) (l*n) (h*n)∩{z|ω z=c}
def hit (a b l h s t p q:ℤ)(c:Bool)(n:ℕ):Set Config:=
  {ω|lowerEvent (region a b l h c n ω) (a*n) (b*n) (s*n) (t*n) (p*n) (q*n)}

theorem hit_measurable (a b l h s t p q:ℤ)(c:Bool)(n:ℕ):
    MeasurableSet (hit a b l h s t p q c n):=by
  let L:=Icc (s*n:ℤ) (p*n:ℤ)
  let R:=Icc (t*n:ℤ) (q*n:ℤ)
  have eq:hit a b l h s t p q c n=⋃ x:L,⋃ y:R,
      {ω|Walk (region a b l h c n ω) (a*n,x.val) (b*n,y.val)}:=by
    ext ω
    simp only [hit,lowerEvent,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,f⟩=>⟨⟨x,hx⟩,⟨y,hy⟩,f⟩,fun ⟨x,y,f⟩=>⟨_,x.2,_,y.2,f⟩⟩
  rw [eq]
  apply MeasurableSet.iUnion; intro x
  apply MeasurableSet.iUnion; intro y
  apply measurableSet_walk
  intro z
  by_cases zD:z∈latticeAxisRectangle (a*n) (b*n) (l*n) (h*n)
  · simpa only [region,mem_inter_iff,zD,true_and,mem_ofPred_eq,Set.preimage,Set.mem_singleton_iff] using
      (measurableSet_singleton c).preimage (measurable_pi_apply z:Measurable (fun ω:Config=>ω z))
  simp [region,zD]

def pattern {ι:Type*}(a b l h s t:ℤ)(p q:ι→ℤ)(c:Bool)(yes no:Finset ι)(n:ℕ):Set Config:=
  {ω|(∀i∈yes,ω∈hit a b l h s t (p i) (q i) c n) ∧ ∀i∈no,ω∉hit a b l h s t (p i) (q i) c n}

theorem patterns_from_opposite_prices {ι:Type*}(a b l h s t:ℤ)(c:Bool)(p q:ι→ℤ)
    (wide:a<b)(tall:l<h)(μ:Measure Config)[IsProbabilityMeasure μ]
    (single:∀i j,∃L:ℝ,Tendsto (fun n=>μ.real (hit a b l h s t (p i) (q j) c n)) atTop (𝓝 L))
    (yes no:Finset ι):
    ∃L:ℝ,Tendsto (fun n=>μ.real (pattern a b l h s t p q c yes no n)) atTop (𝓝 L):=by
  classical
  induction no using Finset.induction_on generalizing yes with
  | empty =>
    by_cases ne:yes.Nonempty
    · obtain ⟨i,hi,pi⟩:=yes.exists_min_image p ne
      obtain ⟨j,hj,qj⟩:=yes.exists_min_image q ne
      obtain ⟨L,lim⟩:=single i j
      refine ⟨L,lim.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
      apply congrArg μ.real
      ext ω
      let G:=region a b l h c n ω
      have sub:G⊆latticeAxisRectangle (a*n) (b*n) (l*n) (h*n):=inter_subset_left
      have np:0<(n:ℤ):=by exact_mod_cast pos
      have W:=mul_lt_mul_of_pos_right wide np
      have H:=mul_lt_mul_of_pos_right tall np
      simp only [hit,pattern,mem_ofPred_eq,Finset.notMem_empty,false_implies,implies_true,and_true]
      constructor
      · intro w e he
        exact lower_mono (mul_le_mul_of_nonneg_right (pi e he) np.le)
          (mul_le_mul_of_nonneg_right (qj e he) np.le) w
      intro all
      have w:=(paired_lower_iff W H sub).mp (And.intro (all i hi) (all j hj))
      simpa only [min_eq_left (mul_le_mul_of_nonneg_right (pi j hj) np.le),
        min_eq_right (mul_le_mul_of_nonneg_right (qj i hi) np.le)] using w
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    have eq (n):pattern a b l h s t p q c ∅ ∅ n=univ:=by ext ω;simp [pattern]
    simp only [eq]
    exact ⟨_,tendsto_const_nhds⟩
  | @insert i F _ ih =>
    obtain ⟨A,x⟩:=ih yes
    obtain ⟨B,y⟩:=ih (insert i yes)
    refine ⟨A-B,(x.sub y).congr ?_⟩
    intro n
    let W:=pattern a b l h s t p q c yes F n
    let E:=hit a b l h s t (p i) (q i) c n
    have pos:pattern a b l h s t p q c (insert i yes) F n=W∩E:=by
      ext ω;simp only [W,E,pattern,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert];tauto
    have neg:pattern a b l h s t p q c yes (insert i F) n=W\E:=by
      ext ω;simp only [W,E,pattern,mem_ofPred_eq,Set.mem_sdiff,Finset.forall_mem_insert];tauto
    rw [pos,neg]
    have sum:=measureReal_sdiff_add_inter (μ:=μ) (s:=W) (hit_measurable a b l h s t (p i) (q i) c n)
    exact sub_eq_of_eq_add sum.symm
#print axioms hit_measurable
#print axioms patterns_from_opposite_prices
end
end KiwiLean.R404.Triangular.Drive.BankMeet
