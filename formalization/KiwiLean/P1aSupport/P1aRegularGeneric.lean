module

public import KiwiLean.P1aSupport.P1aGenericFeasibility
public import KiwiLean.P1aSupport.P1aNearbyRegular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

namespace KiwiLean.P1a
open Set Filter Matrix
open scoped BigOperators Topology RealInnerProductSpace

/-- Coordinate matrix of all affine-score differences. The intercept
coordinate is `none`; equal-label rows are identically zero and add
no genericity constraint. -/
noncomputable def regularityRows {X P J V : Type*} [Fintype J] [DecidableEq P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : OrthonormalBasis J ℝ V) (pos : X→V)
    (r : X × (P × P)) (c : P × Option J) : ℝ :=
  ((if c.1=r.2.1 then 1 else 0)-(if c.1=r.2.2 then 1 else 0)) *
    c.2.elim 1 (fun j => ⟪B j,pos r.1⟫)

abbrev LabelConstraint (X P : Type*) (label : X→P) := {r : X × P // r.2≠label r.1}

def liftConstraint {X P : Type*} {label : X→P}
    (r : LabelConstraint X P label) : X × (P×P) :=
  (r.val.1,label r.val.1,r.val.2)

private theorem all_coord_fun_as_sum {I : Type*} [Fintype I] [DecidableEq I] (x : I→ℝ) :
    (∑ i, x i • (Pi.single i (1:ℝ)))=x := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_ite_eq]

private theorem coordinate_dual_eval {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I→ℝ)→L[ℝ] ℝ) (x : I→ℝ) :
    f x=∑ i,f (Pi.single i 1)*x i := by
  conv_lhs => rw [←all_coord_fun_as_sum x]
  simp [mul_comm]

private theorem regularityRows_pair {X P J V : Type*} [Fintype P] [Fintype J]
    [DecidableEq P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : OrthonormalBasis J ℝ V) (pos : X→V)
    (x : X) (p q : P) (a : (P×Option J)→ℝ) :
    (∑ i, a i*regularityRows B pos (x,p,q) i) =
      (⟪∑ j,a (p,some j) • B j,pos x⟫+a (p,none)) -
      (⟪∑ j,a (q,some j) • B j,pos x⟫+a (q,none)) := by
  let f (z : P) (j : Option J) : ℝ := a (z,j)*(j.elim 1 fun i => ⟪B i,pos x⟫)
  have he (z : P) : (∑ j,f z j) = ⟪∑ j,a (z,some j) • B j,pos x⟫+a (z,none) := by
    rw [Fintype.sum_option,sum_inner]
    simp [f,real_inner_smul_left,add_comm]
  calc
    _ = ∑ z,∑ j,((if z=p then 1 else 0)-(if z=q then 1 else 0))*f z j := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro j _
      unfold regularityRows f
      dsimp only
      ring
    _ = (∑ j,f p j)-(∑ j,f q j) := by
      simp_rw [←Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
      simp
    _ = _ := by rw [he,he]

theorem strictlyRealized_iff_separator {X P J V : Type*} [Fintype P] [Fintype J]
    [DecidableEq P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : OrthonormalBasis J ℝ V) (pos : X→V) (label : X→P) :
    StrictlyRealized pos label ↔
      ∃ f : ((P×Option J)→ℝ)→L[ℝ] ℝ,∀ r : LabelConstraint X P label,
        0<f (regularityRows B pos (liftConstraint r)) := by
  classical
  constructor
  · rintro ⟨v,a,ha⟩
    let W (i : P×Option J) := i.2.elim (a i.1) (fun j => ⟪B j,v i.1⟫)
    let f : ((P×Option J)→ℝ)→L[ℝ] ℝ := ∑ i,W i • ContinuousLinearMap.proj i
    refine ⟨f,?_⟩
    rintro ⟨⟨x,j⟩,hj⟩
    change 0< f (regularityRows B pos (x,label x,j))
    have hF : f (regularityRows B pos (x,label x,j)) =
        ∑ i,W i*regularityRows B pos (x,label x,j) i := by
      simp [f,smul_eq_mul]
    rw [hF,regularityRows_pair]
    simp only [W,Option.elim_some,Option.elim_none,B.sum_repr']
    exact sub_pos.mpr (ha x j hj)
  · rintro ⟨f,hf⟩
    let W (i : P×Option J) := f (Pi.single i 1)
    refine ⟨fun l => ∑ j,W (l,some j) • B j,fun l => W (l,none),?_⟩
    intro x j hj
    have H := hf ⟨(x,j),hj⟩
    change 0<f (regularityRows B pos (x,label x,j)) at H
    rw [coordinate_dual_eval f,regularityRows_pair] at H
    exact sub_pos.mp H

theorem regularityRows_continuous {X P J V : Type*} [Fintype J] [DecidableEq P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : OrthonormalBasis J ℝ V) (r : X×(P×P)) (c : P×Option J) :
    Continuous (fun pos : X→V => regularityRows B pos r c) := by
  unfold regularityRows
  apply continuous_const.mul
  cases c.2 with
  | none => exact continuous_const
  | some j => exact Continuous.inner continuous_const (continuous_apply r.1)

theorem strictlyRealized_of_nearby_generic {X P J V : Type*} [Fintype X] [Fintype P] [Fintype J]
    [DecidableEq P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : OrthonormalBasis J ℝ V) (pos : X→V) (label : X→P)
    (hg : MatrixGenericAt (regularityRows (X := X) (P := P) B) pos)
    (hnear : ∀ r>0, ∃ y : X→V, (∀ x,‖y x-pos x‖<r) ∧ StrictlyRealized y label) :
    StrictlyRealized pos label := by
  classical
  by_contra hn
  let M (y : X→V) (i : LabelConstraint X P label) := regularityRows B y (liftConstraint i)
  have HM : ∀ i j,Continuous (fun y => M y i j) :=
    fun i j => regularityRows_continuous B (liftConstraint i) j
  have HG : MatrixGenericAt M pos := fun n r c => hg n (liftConstraint ∘ r) c
  have H := no_separator_near_generic M HM pos HG (fun he => hn ((strictlyRealized_iff_separator B pos label).mpr he))
  have Hole : {y | ¬∃ f : ((P×Option J)→ℝ)→L[ℝ] ℝ,∀ i,0<f (M y i)}∈𝓝 pos := H
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp Hole
  obtain ⟨y,hy,hyreg⟩ := hnear r hr
  have Hdist : y∈Metric.ball pos r := by
    change dist y pos<r
    exact (dist_pi_lt_iff hr).mpr (fun x => by rw [dist_eq_norm]; exact hy x)
  exact (hB Hdist) ((strictlyRealized_iff_separator B y label).mp hyreg)

/-- The generic regular conclusion from the smoothed allocation data.
The label is fixed before taking nearby configurations. -/
theorem regular_partition_of_smoothed_proportions
    {V P C J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C] [Fintype J]
    (X : Finset V) (col : V→C) (basis : OrthonormalBasis J ℝ V)
    (hgen : MatrixGenericAt (regularityRows (X := Point X) (P := P) basis) (fun x => x.val))
    (d k : ℕ) (hd : 0<d) (hdk : d≤k)
    (mass : ℕ → P → Point X → ℝ) (err ε : ℕ→ℝ)
    (hm : ∀ n l x,0≤mass n l x ∧ mass n l x≤1)
    (hpoint : ∀ n x,∑ l,mass n l x=1)
    (hcell : ∀ l,Tendsto (fun n => ∑ x,mass n l x) atTop (𝓝 (k:ℝ)))
    (herr : Tendsto err atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hcap : ∀ n l,(d:ℝ)≤cappedMass (colorMass (fun x : Point X => col x.val) (mass n l))+err n)
    (v : ℕ→P→V) (a : ℕ→P→ℝ)
    (hrep : ∀ n l x,0<mass n l x → ∃ y : V, ‖y-x.val‖≤ε n ∧
      ∀ m, m≠l → ⟪v n m,y⟫+a n m < ⟪v n l,y⟫+a n l) :
    ∃ assign : Point X → P,
      (∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card) ∧
      StrictlyRealized (fun x => x.val) assign := by
  obtain ⟨assign,hc,hn⟩ :=
    nearby_regular_of_approximate_proportions X col d k hd hdk mass err ε hm hpoint hcell herr hε hcap v a hrep
  exact ⟨assign,hc,strictlyRealized_of_nearby_generic basis _ assign hgen hn⟩

#print axioms regular_partition_of_smoothed_proportions
#print axioms strictlyRealized_of_nearby_generic
end KiwiLean.P1a
