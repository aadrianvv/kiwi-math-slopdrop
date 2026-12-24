# No uniform nowhere-zero flow bound even for simple 2-designs

For every odd integer \(p\ge3\) and all sufficiently large primes \(q\) with \(q\equiv3\bmod 4\) and \(q\equiv1\bmod 15p\), there is a simple nonsymmetric \(2\)-\((2q,q,\lambda)\) design and a distinguished block \(B\) such that every integral zero-sum flow has \(f(B)\equiv0\bmod p\). In particular no fixed constant bounds the values required in a nowhere-zero integral flow over all nonsymmetric simple 2-designs. This strengthens the separate exact 62-point counterexample to [Akbari–Khosrovshahi–Mofidi, BCC22.1, 2009](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/prob22.pdf#page=2), restated [as Conjecture 1.2 here](https://arxiv.org/pdf/2101.00867#page=2). It does not contradict the old existence theorem for integral flows with design-dependent bounds, and it does not address Steiner triple systems. Focused searches for uniform flow bounds and their counterexamples in 2-designs did not identify an earlier such obstruction.

## 1. Cross families and the modular test

Let the point set be the disjoint union of two \(q\)-sets \(B,W\), and include \(B,W\) as blocks. We will add simple families of cross blocks of cardinality \(q\), each crossing \(B\) in a positive multiple \(t\) of \(p\). If all three pair counts in the result agree, this is the desired design: summing the pointwise flow equations over \(B\) gives \(q f(B)\equiv0\bmod p\), as all other blocks meet \(B\) in multiples of \(p\); hence \(f(B)\equiv0\bmod p\).

Each cross family has \(N=q^2S\) blocks, and by construction its pair count is constant within each of the classes \(BB,BW,WW\). Denote the three counts for one fixed pair of each class by those names. Double counting gives
\[
 BB=\frac{N t(t-1)}{q(q-1)},\qquad BW=\frac{N t(q-t)}{q^2},\qquad
 WW=\frac{N(q-t)(q-t-1)}{q(q-1)}.
\]
Use the coordinates
\[
 x=BB-BW
   = S\,\frac{t((2q-1)t-q^2)}{q-1},\qquad
 z=\frac{BB-WW}{q}=S(2t-q).
 \tag{1}
\]
The target for the cross families alone is \(x=-1,\ z=0\), exactly what \(B,W\) correct.

A useful cross family comes from taking all translates of the nonzero quadratic residues on each \(q\)-set and using the **complement** of the translate on \(W\). The nonzero residues \(R\) have size \(t_0=(q-1)/2\), each pair of distinct points occurs in \((q-3)/4\) translates, and there are \(q\) distinct translates (as \(q\) is prime). For completeness, the overlap at shift \(a\ne0\) follows by expanding the two indicators \(\mathbf1_R(u)=(1+\chi(u)-\mathbf1_{u=0})/2\). The character correlation \(\sum_u\chi(u)\chi(u+a)=-1\) follows via the bijection \(u\mapsto u/(u+a)\) omitting \(1\), and the two exceptional characters \(\chi(a),\chi(-a)\) cancel since \(q\equiv3\bmod4\). Thus \(R\)'s translates are a 2-design, as are their complements. The product of the two local block families has constant \(BB,WW\) by the two local 2-designs, and constant \(BW\) by the product of the replications. It has \(N=q^2\) distinct blocks, so its coordinates are
\[
 S_0=1,\qquad x_0=-(3q-1)/4,\qquad z_0=-1.
 \tag{2}
\]

For each \(d=3,5\) and \(s=\pm1\), put \(h=(q-1)/d\), \(L=q-1\), and \(t=(d+s)L/(2d)\). In each half over \(\mathbb F_q\), take the orbit under the full affine group of a \(t\)-set consisting of the first \((d+s)/2\) consecutive cosets, in cyclic quotient order, of the scalar subgroup of order \(h\), omitting \(0\). Its affine stabilizer consists precisely of that scalar subgroup. Indeed the multiplier map is injective on the stabilizer (a nontrivial translation in the prime field is transitive), so the stabilizer is abelian and commutes with an order-\(h\) nonidentity multiplier (for large \(q\), \(h>1\)); this forces all translation parts to vanish. In the cyclic quotient a proper nonempty interval of consecutive cosets is preserved by no nonidentity shift, since it has a unique entry boundary. Thus the local orbit has \(qd\) distinct blocks and by affine 2-transitivity is a 2-design. The product of the two local orbits, complementing on \(W\), again has constant counts of all three pair types. Here \(N=q^2d^2\), \(S=d^2\), and by (1) the \(z\)-coordinate is
\[
 z_{d,s}=s d L-d^2.
 \tag{3}
\]
All five values of \(t\) used are multiples of \(p\): for (2) use that \(p\) is odd and divides \(L\), and for (3) use \(dp\mid L\). They are bounded away from \(0\) and \(q\) as fractions of \(q\).

## 2. Integer balancing in the two coordinates

For a type \((d,s)\), if the net \(z\) from the four affine types is nonnegative, adding that many copies of (2) cancels \(z\). Its contribution to the final \(x\) after this cancellation is
\[
 F_{d,s}(q)= x_{d,s}-\frac{3q-1}{4}z_{d,s}
     =\frac{s}{4}\big[(2s-d)q^2+(-3s-2d)q+(s+d)\big].
 \tag{4}
\]
The four integers in (4) have common gcd \(1\). In fact
\[
 2(F_{d,+}+F_{d,-})=(2q-1)(q-1),\qquad
 2(F_{d,-}-F_{d,+})=d(q^2+2q-1).
\]
An odd prime dividing both values for fixed \(d\) must divide \(d\): the first relation forces \(q\equiv 1\) or \(1/2\) in its field, making \(q^2+2q-1\) equal respectively to \(2\) or \(1/4\), both nonzero. Taking both \(d=3,5\) eliminates odd common divisors. For \(q\equiv3\bmod8\) the numerator of \(F_{5,+}\) is \(4\) modulo 8, and for \(q\equiv7\bmod8\) the numerator of \(F_{3,+}\) is \(4\) modulo 8, eliminating a common factor 2.

Bézout now gives signed integers \(n_{d,s}\) with \(\sum n_{d,s}F_{d,s}=-1\), all of size polynomial in \(q\): combine each pair into its gcd, then combine the two gcds into 1, using bounded Bézout coefficients for two integers at each step (for example \(O(q^4)\) suffices). For each \(d\), \(F_{d,+}<0<F_{d,-}\) for large \(q\). Adding
\[
 (F_{d,-},-F_{d,+})
\]
to \((n_{d,+},n_{d,-})\) leaves their \(F\)-sum unchanged and increases their \(z\)-sum by
\[
 \frac{d}{2}\big[(2q-1)(q-1)^2-d^2(q^2+2q-1)\big]>0
\]
for large \(q\), by (3) and the preceding sum and difference formulas. Adding polynomially many such pairs makes all four counts nonnegative and makes \(Z=\sum n_{d,s}z_{d,s}\ge0\); every term is initially polynomial and each increase is a positive integer. Choose \(n_{d,s}\) copies of each affine family and \(Z\) copies of (2). Algebraically, their total coordinates are \((-1,0)\).

## 3. Realizing the copies without repeated blocks

The preceding step requires only polynomially many copies of families, each of size at most \(25q^2\); there is no need to reuse even one block. Use separate arbitrary permutations of the labels in \(B,W\) for each copy, which preserve all three pair counts. Greedily place the copies. Under independent uniform permutations of the two halves, each specified block in the new family is uniform over the \(\binom qt^2\) possible blocks of its type. If the total already placed has size \(M\), the expected number of collisions is at most \(25q^2 M/\binom qt^2\), less than one for all large \(q\) since \(M\) is polynomial and the allowed \(t/q\)'s stay in a fixed compact subinterval of \((0,1)\). Hence a disjoint placement exists at every step. Individual families were already simple; the two monochromatic blocks are never reused.

Their final \(x=-1,z=0\) is repaired by \(B,W\), so all pairs occur equally often. Some cross family is used (otherwise \(x\) could not be \(-1\)), giving positive pair index and more than \(2q\) blocks. Dirichlet's theorem supplies arbitrarily large primes \(q\) in the indicated residue class: the conditions modulo \(4\) and \(15p\) combine to a class coprime to \(60p\). As \(p\) can be taken larger than any proposed flow bound, the modular test proves the claimed unboundedness for simple designs.
