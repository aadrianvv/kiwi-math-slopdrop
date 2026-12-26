import KiwiLean.R033.UnitRightHeight
import KiwiLean.R033.BoundedColumn
import KiwiLean.R033.SechUnitPrice
/-! An actual strictly positive common price for every direct or reflected
Kac right-end kernel on a compact frequency interval, including w=0 and
any noise interval [a,1] with 0≤a≤1/2. Neither the absolute path nor its
orthant probability is a hypothesis; even the two orientations may be
mixed within the same countably long simultaneous test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM KiwiLean.P4b.Gauss
open scoped ENNReal unitInterval Topology

theorem unit_right_floor (F:FBM.{0} (1/2)){K C:ℝ}(k0:0≤K)(c0:0≤C):
    ∃p:ℝ,0<p ∧ p≤1 ∧ ∀{a J:ℝ}(_a0:0≤a)(a2:a≤1/2),(1≤J)→J≤3→
      ∀{ι:Type}[Countable ι](v:ι→Bool×ℝ),(∀i,(v i).2∈Icc 0 K)→
        p≤F.μ.real {z|∀i,unitRightRead F (show a≤1 by linarith only [a2]) J (v i) z≤-C}:=by
  obtain ⟨M,H,m0,hp,high⟩:=positive_uniform_right_high_wall F k0
  let c:ℝ:=exp (-3*K)^2/2
  have cp:0<c:=div_pos (sq_pos_of_pos (exp_pos _)) (by norm_num)
  let V:ℝ:=exp (((M+C)/c)^2*1)
  have vp:0<V:=exp_pos _
  let p:=min 1 (H^2/V)
  refine ⟨p,lt_min zero_lt_one (div_pos (pow_pos hp 2) vp),min_le_left _ _,?_⟩
  intro a J a0 a2 j1 j3 ι _ v loc
  have ab:a<1:=by linarith only [a2]
  let X:=unitRightRead F ab.le J
  let Gr:=fun i j:Bool×ℝ=>∫y in a..1,rightWeight j.1 j.2 1 J y*rightWeight i.1 i.2 1 J y
  have gaussian:IsGaussianProcess X F.μ:=(smoothBrown_gaussian F ab.le).comp_right (fun i:Bool×ℝ=>rightLoad i.1 i.2 1 J)
  have cen(i:Bool×ℝ):(∫z,X i z ∂F.μ)=0:=smoothBrown_centered F ab _
  have cov(i j:Bool×ℝ):cov[X i,X j;F.μ]=Gr i j:=unitRightRead_cov F ab i j
  have mX(i:ι):Measurable (X (v i)):=smoothBrown_meas F ab.le _
  apply ge_of_tendsto (finite_test_limit (μ:=F.μ) mX (fun _=>-C))
  apply Eventually.of_forall
  intro S
  classical
  by_cases ne:S.Nonempty
  · let j:S:=⟨ne.choose,ne.choose_spec⟩
    let Vt:=fun i:S=>v i
    have d:Gr (Vt j) (Vt j)≤1:=(unit_right_gram a0 a2 j1 j3 (loc j) (loc j) (v j).1 (v j).1).2
    have lo(i:S):c≤Gr (Vt i) (Vt j):=(unit_right_gram a0 a2 j1 j3 (loc i) (loc j) (v i).1 (v j).1).1
    have b:=bounded_column_price (centered_grid gaussian cen cov Vt) j 1 d cp m0 c0 lo
    rw [←orthant_law (gaussian_grid gaussian Vt).aemeasurable] at b
    have top:H≤Orthant (fun z i=>X (Vt i) z) F.μ (fun _=>M):=
      (high a0 ab j1).trans (measureReal_mono (fun _ hz i=>hz (v i) (loc i)))
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ vp).2
    rw [mul_comm]
    exact (pow_le_pow_left₀ hp.le top 2).trans b
  · have em:S=∅:=Finset.not_nonempty_iff_eq_empty.mp ne
    subst S
    have E:{z| (fun i:(↥(∅:Finset ι))=>X (v i) z)≤(fun _=>-C)}=univ:=by ext z;simp
    simpa only [Orthant,E,probReal_univ] using (min_le_left 1 (H^2/V))
#print axioms unit_right_floor
end KiwiLean.R033
