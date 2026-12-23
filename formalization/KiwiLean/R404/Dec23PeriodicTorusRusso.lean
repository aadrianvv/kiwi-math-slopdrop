import KiwiLean.R404.Dec23PeriodicContactGates
import KiwiLean.R404.Dec23PeriodicPivotalPrice
import KiwiLean.R404.FiniteBernoulliRusso
/-! Exact finite homogeneous Russo evaluation for ANY number of marked
vertices belonging to a single actual periodic open component. In the
interior of a chart avoiding all tags, one losing pair is enough: there
is no union-bound surcharge for the number of ordered pairs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Function MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators
variable {Γ ι:Type*} [AddCommGroup Γ]

theorem together_increasing (π:Site→+Γ)(tags:ι→Site):IncreasingColors {w|together π tags w}:=by
  intro hi lo links dom a b
  obtain ⟨x,hx,y,hy,path⟩:=links a b
  exact ⟨x,hx,y,hy,path.mono (fun z hz=>dom (π z) hz)⟩

def togetherFlag (π:Site→+Γ)(tags:ι→Site)(x:Γ):Set (Γ→Bool):=
  {w|together π tags (update w x true) ∧ ¬together π tags (update w x false)}

theorem exact_flag [Fintype Γ](π:Site→+Γ)(tags:ι→Site)(i:Γ):pivotal {w|together π tags w} i=togetherFlag π tags i:=by
  ext w
  have monot:together π tags (update w i false)→together π tags (update w i true):=by
    intro low
    apply together_increasing π tags low
    intro j h
    by_cases e:j=i
    · subst j;simp
    · simpa only [Function.update_of_ne e] using h
  have idn:Function.update w i (w i)=w:=Function.update_eq_self _ _
  change (¬(together π tags w ↔ together π tags (update w i (!(w i))))) ↔
      together π tags (update w i true) ∧ ¬together π tags (update w i false)
  cases eq:w i
  · rw [eq] at idn
    simp only [Bool.not_false,idn] at monot ⊢
    tauto
  · rw [eq] at idn
    simp only [Bool.not_true,idn] at monot ⊢
    tauto

theorem together_difference [Fintype Γ](π:Site→+Γ)(tags:ι→Site)(p q:Icc (0:ℝ) 1)(order:(p:ℝ)<q):
    ∃u:Icc (0:ℝ) 1,(u:ℝ)∈Ioo (p:ℝ) (q:ℝ) ∧
      (quotientBits Γ q).real {w|together π tags w}-(quotientBits Γ p).real {w|together π tags w}=
      ((q:ℝ)-p)*∑i:Γ,(quotientBits Γ u).real (togetherFlag π tags i):=by
  obtain ⟨u,bet,eq⟩:=finiteColorLaw_diff_russo _ (together_increasing π tags) p q order
  refine ⟨u,bet,?_⟩
  simpa only [exact_flag] using eq

theorem together_flag_four (π:Site→+Γ)(tags:ι→Site)(i:Site){t:ℕ}(t2:2≤t)
    (sep:∀j,Disjoint (boxAround i (t+1)) (π ⁻¹' {π (tags j)}))
    (inj:Set.InjOn π (boxAround i t)):
    togetherFlag π tags (π i)⊆{w|FourBox (broadcast π w) i t}:=by
  intro w h
  obtain ⟨a,b,yes,no⟩:=lost_pair π tags w (π i) h.1 h.2
  have off:Disjoint (boxAround i (t+1)) ((π ⁻¹' {π (tags a)})∪(π ⁻¹' {π (tags b)})):=by
    exact disjoint_union_right.mpr ⟨sep a,sep b⟩
  exact positiveContact_subset π _ _ i t2 off inj ⟨yes,no⟩

#print axioms together_difference
#print axioms together_flag_four
end KiwiLean.R404.Triangular.PeriodicPlateau