import KiwiLean.R404.Dec26RectangleGauge

/-! A signed integer orbit records the exact scan of an oriented walk,
but is inductive in the forward, last-edge direction. A genuine nonzero
winding walk yields unbounded displacements in the very same colored
component by repeating it; no finite cut is assumed nor an area explored. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph
open scoped Classical
noncomputable section

inductive Orbit (S:Set Site)(x y a:Site) : Site→ℤ→Prop
  | start (ok:a∈S): Orbit S x y a a 0
  | step {u v:Site}{t:ℤ}(old:Orbit S x y a u t)(edge:adjacent u v)(openV:v∈S):
      Orbit S x y a v (t+differentialRay x y u v)

theorem orbit_in {S:Set Site}{x y a b:Site}{v:ℤ}(o:Orbit S x y a b v):b∈S:=by
  cases o with
  | start ok => exact ok
  | step _ _ h => exact h

theorem extend_orbit {S:Set Site}{x y a u v:Site}(p:latticeWalkGraph.Walk u v)
    (openP:∀z∈p.support,z∈S){t:ℤ}(past:Orbit S x y a u t):
    Orbit S x y a v (t+differenceScan p x y):=by
  induction p generalizing t with
  | nil => simpa [differenceScan,scan,SimpleGraph.Walk.darts] using past
  | @cons u b v ed q ih =>
    have tail:∀z∈q.support,z∈S:=fun z hz=>openP z (List.mem_cons_of_mem u hz)
    have one:=past.step (show adjacent u b from ed) (tail _ q.start_mem_support)
    have actual:=ih tail one
    have split:differenceScan (.cons ed q) x y=differentialRay x y u b+differenceScan q x y:=by
      simp only [differenceScan,differentialRay,scan,SimpleGraph.Walk.darts,List.map_cons,List.sum_cons]
      omega
    simpa only [split,add_assoc] using actual

theorem unbounded_actual_winding {S:Set Site}{x y a:Site}(p:latticeWalkGraph.Walk a a)
    (openP:∀z∈p.support,z∈S)(nonzero:differenceScan p x y≠0)(bound:ℤ):
    ∃z,Orbit S x y a a z ∧ bound < |z|:=by
  let k:=differenceScan p x y
  have repeats (n:ℕ):Orbit S x y a a ((n:ℤ)*k):=by
    induction n with
    | zero => simpa using (Orbit.start (x:=x) (y:=y) (openP a p.start_mem_support))
    | succ n ih =>
      have nex:=extend_orbit p openP ih
      simpa only [Nat.cast_succ,add_mul,one_mul,k] using nex
  obtain ⟨n,large⟩:=exists_nat_gt bound
  refine ⟨(n:ℤ)*k,repeats n,?_⟩
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℤ))]
  have pos:0 < |k|:=abs_pos.mpr nonzero
  calc bound < (n:ℤ) := large
       _ = (n:ℤ)*1:=by ring
       _ ≤ _:=mul_le_mul_of_nonneg_left (by omega) (by positivity)

#print axioms unbounded_actual_winding
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
