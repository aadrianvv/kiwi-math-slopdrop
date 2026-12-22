import KiwiLean.S0002.LaurentWeight

/-! Integer Laurent polynomial evaluator for the Schäffer certificate.
Coefficients are pairs (a,b) representing a+bJ, J²=-e. The radius is the
absolute maximum represented exponent. No floating operations occur. -/
namespace KiwiLean.S0002.LaurentGrid
open Laurent
abbrev C := Int × Int

def cadd (x y : C) : C := (x.1+y.1,x.2+y.2)
def cscale (x : C) (k : Int) : C := (k*x.1,k*x.2)
def cmul (e : Int) (x y : C) : C := (x.1*y.1-e*x.2*y.2,x.1*y.2+x.2*y.1)
structure Poly where
  rad : Nat
  xs : Array C
  deriving Inhabited

def constP (i : Int) : Poly := ⟨0,#[(i,0)]⟩
def scale (p : Poly) (k : Int) : Poly := ⟨p.rad,p.xs.map fun x => cscale x k⟩
def add (p q : Poly) : Poly := Id.run do
  let n := max p.rad q.rad
  let mut a := Array.replicate (2*n+1) (0,0)
  for i in [:p.xs.size] do
    let j := i+n-p.rad
    a := a.set! j (cadd a[j]! p.xs[i]!)
  for i in [:q.xs.size] do
    let j := i+n-q.rad
    a := a.set! j (cadd a[j]! q.xs[i]!)
  return ⟨n,a⟩
def mul (e : Int) (p q : Poly) : Poly := Id.run do
  let n := p.rad+q.rad
  let mut a := Array.replicate (2*n+1) (0,0)
  for i in [:p.xs.size] do
    let x := p.xs[i]!
    if x ≠ (0,0) then
      for j in [:q.xs.size] do
        let y := q.xs[j]!
        if y ≠ (0,0) then
          a := a.set! (i+j) (cadd a[i+j]! (cmul e x y))
  return ⟨n,a⟩
def powers (e : Int) (p : Poly) (k : Nat) : Array Poly := Id.run do
  let mut a := #[constP 1]
  for i in [:k] do a := a.push (mul e a[i]! p)
  return a

def coeff : List (Nat × Nat × Int) :=
  [(0,1,-6249),(0,2,631),(0,3,9594),(0,4,-6558),
   (1,0,-33318),(1,1,73021),(1,2,-20151),(1,3,-25018),
   (2,0,169303),(2,1,-268088),(2,2,69638),
   (3,0,-418243),(3,1,398904),(3,2,-67179),
   (4,0,551241),(4,1,-215909),(5,0,-372659),(6,0,101677)]

/-- The arithmetic is a literal port of the independent integer Laurent
verifier's coefficients and operations. -/
def evalCoefficients (ii jj : Nat) : Int × Int × Int × Poly × Poly := Id.run do
  let i : Int := ii
  let j : Int := jj
  let N : Int := 72
  let d := N*N+i*i
  let e := d+j*j
  let D := 4*e*e*d
  let DR := 2*D*D
  let DT := D^3
  let M := 1000*DR^6*DT^4
  let a := #[i,-N,0]
  let b := #[j*N,j*i,-d]
  let c := #[N,i,j]
  let X : Array Poly := (Array.range 3).map (fun k => ⟨1,#[(a[k]!*e,b[k]!),(0,0),(a[k]!*e,-b[k]!)]⟩)
  let sq := X.map (fun x => mul e x x)
  let dsq := (Array.range 3).map (fun k => scale X[k]! (4*c[k]!))
  let mut R := constP (-D*D)
  let mut Rp := constP 0
  for k in [:3] do
    R := add R (scale (mul e sq[k]! sq[k]!) 3)
    Rp := add Rp (scale (mul e sq[k]! dsq[k]!) 6)
  let T := scale (mul e (mul e sq[0]! sq[1]!) sq[2]!) 27
  let mut Tp := constP 0
  for k in [:3] do
    Tp := add Tp (scale (mul e (mul e dsq[k]! sq[(k+1)%3]!) sq[(k+2)%3]!) 27)
  let rr := powers e R 6
  let tt := powers e T 4
  let mut F := constP 0
  let mut A := constP 0
  for (s,t,c) in coeff do
    let fac := c*DR^(6-s)*DT^(4-t)
    F := add F (scale (mul e rr[s]! tt[t]!) fac)
    if 0<s then
      A := add A (scale (mul e (mul e rr[s-1]! Rp) tt[t]!) (fac*s))
    if 0<t then
      A := add A (scale (mul e (mul e rr[s]! tt[t-1]!) Tp) (fac*t))
  return (d,e,M,F,A)

def coeffAt (p : Poly) (m : Nat) : C := p.xs.getD (p.rad+m) (0,0)

def gridNumerator (ii jj : Nat) : Int × Int := Id.run do
  let (d,e,M,F,A) := evalCoefficients ii jj
  let mut p : Int := 0
  for m in [3:25] do
    let xy := if m%2=0 then coeffAt F m else coeffAt A m
    p := p + 4*(xy.1^2+e*xy.2^2)*Laurent.weight m*(if m%2=0 then 1 else d*e)
  return (p,Laurent.W*M*M)

def gridPass (i j : Nat) : Bool :=
  let (p,q) := gridNumerator i j
  decide (q < 4*p ∧ 2*p < 3*q)

-- First arithmetic smoke check; no native_decide is used by this proof.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem origin_pass : gridPass 0 0 = true := by decide +kernel

#print axioms origin_pass
end KiwiLean.S0002.LaurentGrid
