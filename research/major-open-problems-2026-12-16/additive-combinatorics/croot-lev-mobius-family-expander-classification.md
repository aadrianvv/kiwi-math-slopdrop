# Small-set expansion of rational Möbius families over prime fields

## Statement and scope

Let \(M(x)\) be a \(2\times2\) matrix of polynomials over \(\mathbb F_p\), of degrees at most \(D\), with determinant not identically zero. It acts as a Möbius map \(L_x\) at every parameter where it is invertible. This includes a bounded-degree rational family after clearing denominators and discarding poles. Let \(C\) be the geometric image closure of \(x\mapsto [M(x)]\) in \(\operatorname{PGL}_2\subset\mathbb P^3\).

**Classification for two independently chosen inputs.** If \(C\) is not contained in a projective line, then for any \(A,B\subset\mathbb F_p\) with \(|A|=|B|=n\le\sqrt p\) and all parameters in \(A\) valid,
\[
 \big|\{L_a(b):a\in A,\ b\in B\}\big|\gg_D n^{11/10}. \tag{1}
\]
Output values may be counted projectively, or one may discard the single value \(\infty\) for sufficiently large \(n\). If invalid parameters are allowed initially, one may discard the \(O_D(1)\) such parameters and apply the bound at comparable size. Conversely, if \(C\) is contained in a projective line, then for every integer \(n\) and all sufficiently large \(p\) depending only on \(D,n\), there exist valid \(A,B\) of size \(n\) with at most \(2n+1\) output values. Thus among nonconstant families the projective-line obstruction is exact for uniform expansion on independent input sets, and this includes every prime scale up to \(\sqrt p\).

In particular, for \(P(x,y)=a(x)y+b(x)\) over \(\mathbb Z\) with \(1,a,b\) linearly independent over \(\mathbb Q\), (1) holds with exponent \(5/4\) instead of \(11/10\) (directly by the affine case of the proof) for all sufficiently large primes and large \(n\le\sqrt p\). Taking \(B=A\) proves the large-input positive conclusion for this class in [Croot–Lev, *Open Problems in Additive Combinatorics* (2007), §7.1](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=22), which restricts to the same input set and fixed integer polynomial. The literal formulation there asks for a coefficient-one inequality also on all bounded input sizes; our degree-dependent constant handles the exponent after a degree-dependent lower threshold on input size, not that extra small-size requirement. **The converse of our independent-input classification is not a converse for that same-input question.** For example, \(xy+x\) has projective-line parameter image but does expand on the same input, as [Stevens–de Zeeuw, Corollary 10 and §5.2](https://arxiv.org/pdf/1609.06284#page=13) already note.

**Prior.** The proof uses the established incidence theorem of [Warren–Wheeler, *Incidences of Möbius Transformations in \(\mathbb F_p\)*, DCG 70 (2023), 1025–1037](https://doi.org/10.1007/s00454-022-00442-4), [preprint Theorem 4](https://arxiv.org/pdf/2107.12286#page=3). Their rational expander applications use particular expressions in three or four variables. Bourgain's \(x^2+xy\) instance and [Hegyvári–Hennecart, Theorem 4](https://hegyvari.web.elte.hu/EXP-EXT.pdf) for \(f(x)+x^k g(y)\) with \(f,x^k\) affinely independent are established, and Stevens–de Zeeuw give the displayed \(5/4\) for Bourgain's particular polynomial. [Tao's 2012/2015 structural theorem](https://arxiv.org/abs/1211.2894) concerns moderate expansion of polynomials on much larger sets, e.g. \(|A||B|\ge C p^{15/8}\). [Yao's Nov. 2026 preprint, Theorem 1.1](https://arxiv.org/pdf/2611.26661#page=2) studies, among other things, \(Af(A)\) for a single fixed Möbius map \(f\); this is a same-input problem of the projective-line type here. A targeted search did not find the exact small-set classification above, which is not priority certification.

## 1. The ratio surface

Work geometrically over \(\overline{\mathbb F}_p\) and write \(G=\operatorname{PGL}_2\). Let \(S\) be the relative Zariski closure of \(C^{-1}C\) in \(G\); it is irreducible, defined over \(\mathbb F_p\), and contains the identity. In the nonline case \(S\) has dimension two. Indeed it is the image closure of a surface and contains a curve. If its dimension were one, each curve \(c^{-1}C\) for \(c\in C\) would equal \(S\). Fixing \(c_0\in C\) gives \(C=c_0S\), and using \(c=c_0s\) then gives \(s^{-1}S=S\) for every \(s\in S\); thus \(S\) is a connected one-dimensional algebraic subgroup. Such a subgroup of \(G\) is a torus or a unipotent subgroup over the algebraic closure, hence lies on a matrix projective line (use diagonal or unipotent triangular coordinates). This contradicts the hypothesis on \(C\).

For the elementary subgroup facts used here and below one can use the standard classification of connected proper algebraic subgroups of \(\operatorname{PGL}_2\) (in particular, [Weisfeiler (1979), §2](https://boris.weisfeiler.com/papers/1979-jalg-pgl2.pdf#page=8)); a two-dimensional connected proper subgroup is a Borel, the stabilizer of a point of \(\mathbb P^1\). For the one-dimensional fact it also suffices to know that a connected one-dimensional algebraic group is commutative. Choose a nonscalar matrix in it of nonzero trace (for \(p>2\)); projective commutativity with this matrix is actual matrix commutativity, because trace forces the proportionality constant to be one. Its matrix centralizer is the two-dimensional algebra spanned by the identity and that matrix.

We use the bounded-degree parametrization
\[
 \Phi(x,x')=[\operatorname{adj}(M(x))M(x')].
\]
Its four homogeneous matrix entries have total degree at most \(2D\); it takes the value \(L_x^{-1}L_{x'}\) when both parameters are valid. The projective closures \(\bar C,\bar S\) have degree \(O_D(1)\): intersect the curve with a generic plane and pull back one equation of degree at most \(D\); intersect the surface with a generic line and pull back its two hyperplanes to equations of degree at most \(2D\). The maps are generically finite onto those images, and Bézout bounds their isolated preimages off the base locus. More explicitly, choose the complementary linear slice outside the closed bad locus of the map, so its image points have nonempty finite fibers on the parametrization domain; every such point has an isolated preimage in this domain, regardless of other components at the base locus. In particular \(\bar S\subset\mathbb P^3\) is the irreducible hypersurface of one homogeneous polynomial \(F\) of degree \(O_D(1)\).

Let \(R=\{h\in G:C h=C\}\) denote the right stabilizer of the curve. This exceptional set has \(O_D(1)\) elements: \(R\subset c^{-1}C\) for each \(c\in C\), and two of these translates must differ, since if all coincided the ratio surface would have dimension one. Bézout for two distinct irreducible curves of bounded degree bounds their intersection. If \(h\notin R\), the number of ordered parameter pairs \(x,x'\in A\) with \(L_x^{-1}L_{x'}=h\) is \(O_D(1)\), since their matrices in \(C\) give points of \(C\cap C h^{-1}\), a bounded intersection. A fixed matrix has at most \(O_D(1)\) parameter preimages as the rational map \(x\mapsto[M(x)]\) is nonconstant; for example use a nonconstant ratio of coordinates. If \(h\in R\), fixing \(x\) still leaves at most \(O_D(1)\) choices of \(x'\), so its multiplicity is \(O_D(n)\). Thus the distinct-ratio set
\[
 T=\{L_x^{-1}L_{x'}:x,x'\in A\}
\]
has size \(\asymp_D n^2\) for sufficiently large \(n\).

## 2. Energy of the ratio set unless it is affine

Consider the left stabilizer \(K=\{g\in G:gS=S\}\). It is an algebraic subgroup, is contained in \(S\) because \(1\in S\), and has defining equations on \(G\) for which degrees are bounded in \(D\). To see the last claim without a stabilizer-degree theorem, note that left multiplication acts projectively linearly on \(\mathbb P^3\). The condition is that \(F(gX)\) be proportional to \(F(X)\) as a polynomial in the four matrix coordinates \(X\); compare coefficients with any fixed nonzero coefficient of \(F\). These are equations of degree \(\deg F\) in the entries of \(g\). The polynomial \(F(gX)\) is nonzero for invertible \(g\), so proportionality is exact on \(G\).

For \(g\in G(\mathbb F_p)\setminus K\), put
\(r(g)=|\{(t,t')\in T^2:tt'^{-1}=g\}|\).
Every participating \(t\) lies in \(S\cap gS\) and determines \(t'\). The polynomial \(F(g^{-1}X)\) does not vanish identically on \(S\). Pulling it back by \(\Phi\) gives a nonzero polynomial in two parameters of degree \(O_D(1)\). Its zero set on \(A\times A\) has size \(O_D(n)\) by the elementary polynomial grid bound, so \(r(g)\ll_D n\).

Suppose \(\dim K\le1\). Each right coset \(K t\) meets \(T\) in \(O_D(n)\) points as well: replace \(g\) by \(X t^{-1}\) in the bounded-degree defining equations of \(K\). At least one such equation does not vanish identically on the surface \(S\), since \(S\) is not contained in the coset of dimension at most one. Pulling back that equation gives the same grid bound. Therefore, for rational cosets,
\[
 \sum_{g\in K(\mathbb F_p)}r(g)=\sum_{K(\mathbb F_p)t}|T\cap K(\mathbb F_p)t|^2
 \ll_D n |T|.
\]
The usual (left) multiplicative energy is \(\mathcal E(T)=\sum_g r(g)^2\). On \(G(\mathbb F_p)\setminus K\), use \(r(g)\ll_D n\) and \(\sum r(g)=|T|^2\). On \(K(\mathbb F_p)\), use \(r(g)\le |T|\) and the preceding restricted sum. Both give
\[
 \mathcal E(T)\ll_D n|T|^2\ll_D n^5. \tag{2}
\]

If \(\dim K=2\), irreducibility and \(K\subseteq S\) imply \(K=S\); thus \(S\) is a Borel. In this case its unique common fixed point is rational because \(S\) is defined over \(\mathbb F_p\) and the Frobenius preserves its unique fixed point. Conjugating by a rational Möbius map sending that point to infinity turns all of \(T\) into affine maps. This is the second case of the next step.

## 3. Incidences give expansion

An output collision \(L_x(b)=L_{x'}(b')\) is exactly \(b=(L_x^{-1}L_{x'})(b')\). The exceptional ratios \(h\in R\) account for \(O_D(n^2)\) collisions by their bounded number and \(O_D(n)\) parameter multiplicities. The other ratios have bounded multiplicity, so the number of collisions is at most \(C_D(n^2+I(B\times B,T))\). Here the incidence grid lies in \(\mathbb F_p^2\); output collisions at infinity still have finite inputs \(b,b'\) and satisfy the same equality of Möbius maps.

If \(\dim K\le1\), apply [Warren–Wheeler, Theorem 4](https://arxiv.org/pdf/2107.12286#page=3), valid since \(n\le\sqrt p\), and use (2):
\[
 I(B\times B,T)
 \ll n^{1/2+7/10}|T|^{3/5}\mathcal E(T)^{1/10}+n^{1/2}|T|
 \ll_D n^{29/10}.
\]
If \(\dim K=2\), conjugate as above and remove the at most one point at infinity from the transformed \(B\). This loses at most \(|T|\) incidences, since every transformed map fixes infinity. Apply [Stevens–de Zeeuw, Theorem 4](https://arxiv.org/pdf/1609.06284#page=3) to the square grid and the \(\asymp_D n^2\) distinct affine lines. Its size conditions hold for sufficiently large \(n\), since \(n^3\ll p^2\) and \(n^3\le |T|^3\). This gives \(I\ll_D n^{11/4}\). The line bound applies directly if every \(L_x\) is affine. In both cases Cauchy–Schwarz divides the square of \(n^2\), the number of input pairs, by their collision count. This proves (1), and gives \(n^{5/4}\) in the affine case. Small bounded \(n\) are harmless by the \(n\) distinct values from any one valid parameter. For affine \(P=a(x)y+b(x)\), the nonline condition is exactly independence of \(1,a,b\), since its matrix coordinates are \([a(x):b(x):0:1]\).

## 4. The exact projective-line obstruction for independent inputs

A constant family has only \(n\) values on any \(n\)-element second input. For a nonconstant line family, choose one rational invertible parameter value \(L_0\). Left translating the matrix line by \(L_0^{-1}\) makes it the projective line spanned by \(I\) and a nonscalar rational matrix \(Q\). By Cayley–Hamilton this span is a two-dimensional commutative algebra. Its invertible part modulo scalar matrices forms a subgroup \(H\le G(\mathbb F_p)\). In the three cases (repeated eigenvalue, distinct split eigenvalues, nonsplit eigenvalues), it is respectively the cyclic group \((\mathbb F_p,+)\), \(\mathbb F_p^\times\), or \(\mathbb F_{p^2}^\times/\mathbb F_p^\times\), of orders \(p,p-1,p+1\). In the first two cases it acts freely on any point off the one or two fixed points; in the nonsplit case it acts freely on all rational points. For the last assertion view projective points as one-dimensional \(\mathbb F_p\)-lines in \(\mathbb F_{p^2}\): if multiplication fixes one such line, its multiplier is in \(\mathbb F_p^\times\).

The parameter image in \(L_0H\) has size at least \(c_D p\) for sufficiently large \(p\), by discarding \(O_D(1)\) invalid parameters and the uniform fiber bound. Identify \(H\) with its cyclic group of exponents. The image exponents, represented in an interval of length \(|H|\), have density bounded below by \(c_D'>0\). By [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245) they contain an arithmetic progression of length \(n+1\) when \(p\) is sufficiently large in terms of \(D,n\). Equivalently we have \(L_0 h_0 h^j\) in the parameter image for \(0\le j\le n\), all distinct. Take \(A\) to consist of one distinct preimage for each of any \(n\) of those matrices. Choose \(b_0\) on a free \(H\)-orbit, and take \(B\) to consist of any \(n\) finite points from the distinct \(h^j(b_0)\), \(0\le j\le n\). Then \(L_a(b)\) belongs to \(\{L_0h_0h^j(b_0):0\le j\le2n\}\). This proves the claimed negative part with independently selectable \(A,B\), which need not be disjoint.
