import KiwiLean.R404.Dec26OrdinaryHoneycombInterface
import Mathlib.Tactic.FinCases

/-! Literal non-branching of the Bernoulli interfaces. At each dual vertex
the three ordered left/right pairs exhaust one directed triangle of
primal colours. Every incoming colour boundary therefore has exactly one
outgoing boundary edge, including all six orientations. -/
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open scoped Matrix

def corner (t : Tri) (i : Fin 3) : Site :=
  if t.2 then ![t.1+east+north,t.1+north,t.1+east] i
  else ![t.1,t.1+east,t.1+north] i
def outEdge (t : Tri) (i : Fin 3) : Step := (sideAt t i,t.2)
def leftIndex (i : Fin 3) : Fin 3 := ![1,0,2] i
def rightIndex (i : Fin 3) : Fin 3 := ![0,2,1] i

theorem first_outEdge (t : Tri) (i : Fin 3) : first (outEdge t i) = t := triAt_sideAt t i
theorem outEdge_first (e : Step) : outEdge (first e) e.1.2 = e := by
  exact Prod.ext (sideAt_triAt e) rfl

theorem out_faces (t : Tri) (i : Fin 3) :
    leftSite (outEdge t i) = corner t (leftIndex i) ∧ rightSite (outEdge t i) = corner t (rightIndex i) := by
  obtain ⟨z,b⟩ := t
  cases b <;> fin_cases i <;>
    simp [corner,leftIndex,rightIndex,outEdge,leftSite,rightSite,reverse,face₀,face₁,sideAt,sideShift,
      add_comm,add_left_comm]

theorem successor_slot : ∀ (c : Fin 3 → Bool) (i : Fin 3), c (leftIndex i) = true →
    c (rightIndex i) = false → ∃! j : Fin 3, c (leftIndex j) = false ∧ c (rightIndex j) = true := by
  have cases' : ∀ a b d : Bool, ∀ i : Fin 3, let c : Fin 3 → Bool := ![a,b,d];
      c (leftIndex i) = true → c (rightIndex i) = false →
      ∃ j : Fin 3, (c (leftIndex j) = false ∧ c (rightIndex j) = true) ∧
        ∀ k, (c (leftIndex k) = false ∧ c (rightIndex k) = true) → k = j := by decide
  intro c i
  have eq : ![c 0,c 1,c 2] = c := by funext j; fin_cases j <;> rfl
  simpa only [eq, ExistsUnique] using cases' (c 0) (c 1) (c 2) i

theorem unique_continuation {w : Config} {e : Step} (he : oriented w e) :
    ∃! h : Step, first h = last e ∧ oriented w h := by
  let t := last e
  let i := e.1.2
  let c (j : Fin 3) := w (corner t j)
  have incoming : outEdge t i = reverse e := outEdge_first (reverse e)
  have faces := out_faces t i
  rw [incoming] at faces
  have a : c (leftIndex i) = true := (congrArg w faces.1.symm).trans he.2
  have b : c (rightIndex i) = false := by
    have H := (congrArg w faces.2.symm)
    simp only [rightSite,reverse_reverse] at H
    exact H.trans he.1
  obtain ⟨j,hj,un⟩ := successor_slot c i a b
  have is (k : Fin 3) : oriented w (outEdge t k) ↔ c (leftIndex k) = false ∧ c (rightIndex k) = true := by
    simp only [oriented,c,(out_faces t k).1,(out_faces t k).2]
  use outEdge t j
  refine ⟨⟨first_outEdge _ _,(is j).mpr hj⟩,?_⟩
  rintro h ⟨hh,co⟩
  have ident : outEdge t h.1.2 = h := by
    change outEdge (last e) h.1.2 = h
    rw [←hh]; exact outEdge_first h
  have k := un h.1.2 ((is _).mp (ident ▸ co))
  exact ident.symm.trans (congrArg (outEdge t) k)

#print axioms unique_continuation
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface

