import KiwiLean.R033.Hadamard
import KiwiLean.R033.VectorObservationLift
import KiwiLean.P4b.FBMQuarterLaw
/-! Place both original iid parity arrays and both independent physical
Brownian sign channels on the same probability space. Disintegrate the
finite Euclidean arrays rather than the Brownian sample space, which is
not required to be standard Borel. Every mesh increment agrees exactly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory

def brownianTwoCell (F:FBM (1/2))(n:ℕ)(w:F.Ω)(j:Fin n):ℝ:=
  F.B (2*((j.val:ℝ)+1)) w-F.B (2*(j.val:ℝ)) w

def twoClock (j:ℕ):ℝ≥0:=⟨2*(j:ℝ),by positivity⟩
theorem twoClock_monotone:Monotone twoClock:=by
  intro i j ij
  change (2:ℝ)*(i:ℝ)≤2*(j:ℝ)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ij) (by norm_num)
def twoIncrement (F:FBM (1/2))(j:ℕ)(w:F.Ω):ℝ:=F.B (twoClock (j+1)) w-F.B (twoClock j) w

theorem two_increment_independent (F:FBM (1/2)):iIndepFun (twoIncrement F) F.μ:=
  F.brownian.toIsPreBrownianReal.hasIndepIncrements.nat (t:=twoClock) twoClock_monotone

theorem twoClock_distance (j:ℕ):nndist (twoClock (j+1):ℝ) (twoClock j:ℝ)=2:=by
  apply NNReal.eq
  rw [coe_nndist,Real.dist_eq]
  change |2*(((j+1:ℕ):ℝ))-2*(j:ℝ)|=(2:ℝ)
  rw [Nat.cast_add,Nat.cast_one,show 2*((j:ℝ)+1)-2*(j:ℝ)=2 by ring]
  norm_num

theorem two_increment_law (F:FBM (1/2))(j:ℕ):HasLaw (twoIncrement F j) (gaussianReal 0 2) F.μ:=by
  have h:=F.brownian.toIsPreBrownianReal.hasLaw_sub (twoClock (j+1)) (twoClock j)
  change HasLaw (twoIncrement F j) (gaussianReal 0 (nndist (twoClock (j+1):ℝ) (twoClock j:ℝ))) F.μ at h
  rw [twoClock_distance] at h
  exact h

theorem two_increment_jointlaw (F:FBM (1/2))(n:ℕ):
    HasLaw (fun w:F.Ω=>fun i:Fin n=>twoIncrement F i.val w) (Measure.pi (fun _:Fin n=>gaussianReal 0 2)) F.μ:=
  ((two_increment_independent F).precomp (g:=fun j:Fin n=>j.val) Fin.val_injective).hasLaw_pi
    (fun j=>two_increment_law F j.val)

theorem brownian_two_cell_law (F:FBM (1/2))(n:ℕ):
    MeasurePreserving (brownianTwoCell F n) F.μ (Measure.pi (fun _:Fin n=>gaussianReal 0 2)):=by
  have e:brownianTwoCell F n=(fun w:F.Ω=>fun j:Fin n=>twoIncrement F j.val w):=by
    funext w j
    change F.B (2*((j.val:ℝ)+1)) w-F.B (2*(j.val:ℝ)) w=F.B (2*((j.val+1:ℕ):ℝ)) w-F.B (2*(j.val:ℝ)) w
    rw [Nat.cast_add,Nat.cast_one]
  refine ⟨Measurable.of_eval (fun j:Fin n=>(F.measurable (2*((j.val:ℝ)+1))).sub (F.measurable (2*(j.val:ℝ)))),?_⟩
  rw [e]
  exact (two_increment_jointlaw F n).map_eq

theorem physical_parity_coupling (F:FBM (1/2))(n:ℕ)
    (P:Measure ((Fin n→ℝ)×(Fin n→ℝ)))[IsProbabilityMeasure P]
    (normal:MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin n=>gaussianReal 0 1))):
    let E:=(Fin n→ℝ)×(Fin n→ℝ)
    ∃Q:Measure ((F.Ω×F.Ω)×(E×E)),IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q (F.μ.prod F.μ) ∧ MeasurePreserving Prod.snd Q (P.prod P) ∧
      ∀ᵐ z ∂Q,hadamardArray n (z.2.1.2,z.2.2.2)=
         (brownianTwoCell F n z.1.1,brownianTwoCell F n z.1.2):=by
  let E:=(Fin n→ℝ)×(Fin n→ℝ)
  let B:=Prod.map (brownianTwoCell F n) (brownianTwoCell F n)
  let Z:E×E→(Fin n→ℝ)×(Fin n→ℝ):=fun z=>hadamardArray n (z.1.2,z.2.2)
  have M:=(brownian_two_cell_law F n).prod (brownian_two_cell_law F n)
  have N:MeasurePreserving Z (P.prod P)
      ((Measure.pi (fun _:Fin n=>gaussianReal 0 2)).prod (Measure.pi (fun _:Fin n=>gaussianReal 0 2))):=
    (gaussian_hadamard_array n).comp (normal.prod normal)
  exact lift_vector_observations (F.μ.prod F.μ) (P.prod P) B Z M.measurable N.measurable
    (M.map_eq.trans N.map_eq.symm)
#print axioms brownian_two_cell_law
#print axioms physical_parity_coupling
end KiwiLean.R033
