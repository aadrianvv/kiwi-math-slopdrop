import KiwiLean.R404.Dec26SparsePositiveSource
/-! Remove every false/algebraic or vanishing point input before using
the finite white simulator. No limit of white crossing probabilities
is an assumption; all retained bits are literal ordinary white paths. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead MeasureTheory Filter GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology BigOperators
noncomputable section

structure WhiteSimulator (μ:Measure Config)(F:ℕ→Set Config)(ε:ℝ) where
  k:ℕ
  denominator:0<k
  Slot:Type
  finite:Fintype Slot
  pattern:Slot→WhitePattern
  accept:(Slot→Prop)→Prop
  cost:∀ᶠ n:ℕ in atTop, μ.real {ω|¬(ω∈F (k*n)↔accept (fun i=>ω∈(pattern i).event n))}≤ε

theorem finite_rare_union {J:Type*}[Fintype J] (μ:Measure Config)[IsFiniteMeasure μ]
    (E:J→ℕ→Set Config)(tiny:∀j,Tendsto (fun n=>μ.real (E j n)) atTop (𝓝 0)):
    Tendsto (fun n=>μ.real (⋃j,E j n)) atTop (𝓝 0):=by
  refine squeeze_zero (fun _=>measureReal_nonneg) (fun n=>measureReal_iUnion_fintype_le ..) ?_
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _=>tiny j)

theorem clean_white_simulator {μ:Measure Config}[IsFiniteMeasure μ]{F:ℕ→Set Config}{δ η:ℝ}
    (A:WhiteApproximant μ F δ)(positive:0<η):Nonempty (WhiteSimulator μ F (δ+η)):=by
  classical
  let _ : Fintype A.Slot:=A.finite
  let rep:=fun i=>∃U:WhitePattern,∀n,A.sample n i=U.event n
  let Good:=(Subtype (fun i=>A.eligible i ∧ rep i))
  let Junk:=(Subtype (fun i=>A.eligible i ∧ ¬rep i))
  let U:=fun j:Good=>Classical.choose j.property.2
  have act (j:Good)(n):A.sample n j.val=(U j).event n:=Classical.choose_spec j.property.2 n
  have tiny (j:Junk):Tendsto (fun n=>μ.real (A.sample n j.val)) atTop (𝓝 0):=
    (A.source _ j.property.1).resolve_left j.property.2
  let bad:=fun n=>⋃j:Junk,A.sample n j.val
  have vanish:Tendsto (fun n=>μ.real (bad n)) atTop (𝓝 0):=finite_rare_union μ _ tiny
  let accept:=fun (T:Good→Prop)=>A.vote (fun i=>∃j:Good,j.val=i ∧ T j)
  have read (n)(ω:Config)(ok:ω∉bad n):
      A.vote (fun i=>ω∈A.sample n i)↔accept (fun j=>ω∈(U j).event n):=by
    rw [A.erase]
    apply iff_of_eq
    apply congrArg A.vote
    funext i
    apply propext
    constructor
    · rintro ⟨yes,mem⟩
      by_cases good:rep i
      · let j:Good:=⟨i,yes,good⟩
        have m':ω∈A.sample n j.val:=mem
        rw [act j n] at m'
        exact ⟨j,rfl,m'⟩
      exact False.elim (ok (mem_iUnion.mpr ⟨(⟨i,yes,good⟩:Junk),mem⟩))
    rintro ⟨j,eq,m⟩
    subst i
    have m':ω∈(U j).event n:=m
    rw [←act j n] at m'
    exact ⟨j.property.1,m'⟩
  refine ⟨{
    k:=A.k
    denominator:=A.denominator
    Slot:=Good
    finite:=inferInstance
    pattern:=U
    accept:=accept
    cost:=?_}⟩
  filter_upwards [A.error,vanish.eventually_lt_const positive] with n err paid
  let fail:={ω|¬(ω∈F (A.k*n)↔A.vote (fun i=>ω∈A.sample n i))}
  have sub:{ω|¬(ω∈F (A.k*n)↔accept (fun j=>ω∈(U j).event n))}⊆fail∪bad n:=by
    intro ω no
    by_cases h:ω∈bad n
    · exact Or.inr h
    exact Or.inl (fun eq=>no (eq.trans (read n ω h)))
  exact (measureReal_mono (μ:=μ) sub).trans ((measureReal_union_le ..).trans (add_le_add err paid.le))

#print axioms finite_rare_union
#print axioms clean_white_simulator
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
