import KiwiLean.R404.TriangularCylinderHarris
/-! An actual root arm and arbitrary disjoint finite site-box tests, independent
under the physical Bernoulli law. The failed-box locations need not be fixed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators
theorem root_all_bad {ι:Type*} [Fintype ι] (p:Set.Icc (0:ℝ) 1) (U:Set Site) (D:ι→Set Site)
    (u:U.Finite) (f:∀i,(D i).Finite) (pair:Pairwise (Disjoint on D)) (away:∀i,Disjoint U (D i))
    {A:Set Config} {E:ι→Set Config} (root:ReadsColors U A) (reads:∀i,ReadsColors (D i) (E i)) :
    (siteLaw p).real (A∩⋂i,E i)=(siteLaw p).real A*∏i,(siteLaw p).real (E i):=by
  let S:Option ι→Set Site:=Option.elim' U D
  let W:Option ι→Set Config:=Option.elim' A E
  have P:Pairwise (Disjoint on S):=by
    intro i j h
    cases i with
    | none => cases j with
              | none => exact (h rfl).elim
              | some j => exact away j
    | some i => cases j with
               | none => exact (away i).symm
               | some j => exact pair (fun e=>h (congrArg some e))
  have J:=siteLaw_iInter_eq_prod_of_disjoint_support p S P (fun i=>by cases i with
    | none => exact u
    | some i => exact f i) W (fun i=>by cases i with
    | none => exact root
    | some i => exact reads i)
  simpa only [Set.iInter_option,Fintype.prod_option,Option.elim',W] using J
def manyBad {ι:Type*} [Fintype ι] (A:Set Config) (E:ι→Set Config) (n:ℕ):Set Config:=
  {ω | ω∈A ∧ ∃s:Finset ι,n≤s.card ∧ ∀i∈s,ω∈E i}
theorem root_many_bad {ι:Type*} [Fintype ι] (p:Set.Icc (0:ℝ) 1) (U:Set Site) (D:ι→Set Site)
    (u:U.Finite) (f:∀i,(D i).Finite) (pair:Pairwise (Disjoint on D)) (away:∀i,Disjoint U (D i))
    {A:Set Config} {E:ι→Set Config} (root:ReadsColors U A) (reads:∀i,ReadsColors (D i) (E i))
    {η:ℝ} (pos:0≤η) (one:η≤1) (price:∀i,(siteLaw p).real (E i)≤η) (n:ℕ) :
    (siteLaw p).real (manyBad A E n)≤(2:ℝ)^(Fintype.card ι)*((siteLaw p).real A*η^n):=by
  let B (s:Finset ι):Set Config:=if n≤s.card then A∩⋂i:s,E i.val else ∅
  have sub:manyBad A E n⊆⋃s:Finset ι,B s:=by
    rintro ω ⟨hw,s,hs,w⟩
    exact mem_iUnion.mpr ⟨s,by simpa only [B,ite_eq_left hs,mem_inter_iff,mem_iInter] using
      (show ω∈A ∧ ∀i:s,ω∈E i.val from ⟨hw,fun i=>w _ i.property⟩)⟩
  have bnd (s:Finset ι):(siteLaw p).real (B s)≤(siteLaw p).real A*η^n:=by
    by_cases h:n≤s.card
    · simp only [B,ite_eq_left h]
      rw [root_all_bad p U (fun i:s=>D i.val) u (fun i=>f i.val)
        (fun i j ne=>pair (fun e=>ne (Subtype.ext e))) (fun i=>away i.val) root (fun i=>reads i.val)]
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      calc
        _ ≤ ∏ _i:s,η:=Finset.prod_le_prod₀ (fun _ _=>measureReal_nonneg) (fun i _=>price i.val)
        _ = η^s.card:=by simp
        _ ≤ η^n:=pow_le_pow_of_le_one pos one h
    · simp only [B,ite_eq_right h,measureReal_empty];exact mul_nonneg measureReal_nonneg (pow_nonneg pos _)
  calc
    _ ≤ (siteLaw p).real (⋃s:Finset ι,B s):=measureReal_mono sub
    _ ≤ ∑s:Finset ι,(siteLaw p).real (B s):=measureReal_iUnion_fintype_le _
    _ ≤ ∑_s:Finset ι,(siteLaw p).real A*η^n:=Finset.sum_le_sum fun s _=>bnd s
    _ = _:=by simp
#print axioms root_many_bad
end KiwiLean.R404.Triangular.Shape
