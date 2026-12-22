# Gardner Problem 7.6 (perimeters of central sections) - working status
AI-generated research draft, not peer reviewed. Verdict so far: NOT YET SETTLED, strong numerical evidence for a NEGATIVE answer.

Strategy (counterexample by bifurcation).
1. At the spheroid x^2+y^2+z^2/a^2=1 the linearised perimeter map is equivalent to the self-adjoint operator
   T_c g(nu)=int_{S^1(nu^perp)} g(w)(1+c(nu x w)_z^2)^{-3/2} dw, c=a^2-1.
2. Floating point: in azimuthal mode 4 its (normalised) determinant changes sign for a between 6 and 8
   (simple eigenvalue crossing). So infinitesimal rigidity FAILS at some spheroid.
3. G(t,f)=F(r_t+f)-F(r_t-f) = 2 A_{t,f} f has an odd crossing on f=0 -> Krasnoselskii bifurcation gives f != 0,
   i.e. two different smooth convex symmetric bodies r_t+f, r_t-f with equal section perimeters.
4. Exact reduction in mode m (cut the sphere at |t|=1/sqrt2; polar-polar block of T_c vanishes): kernel exists iff the
   floor(m/2)-size symmetric matrix Delta_ij=<psi_i,T_ee psi_j> on the Volterra solutions near the equator is singular.
