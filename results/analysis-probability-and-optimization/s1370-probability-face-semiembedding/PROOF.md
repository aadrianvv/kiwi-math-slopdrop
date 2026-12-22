# A closed probability face does not make a semi-embedding

There is an injective, reversible, uniformly minorized Markov convolution on \(L^1[0,1]\) with dense range and closed image of the probability densities, but whose image of the unit ball is not closed. This answers the same-operator question in Martínez–Abejón, Odell and Popov, [*Some open problems on the geometrical structure of \(L^1\)*, Mat. Stud. 24 (2005), §8, Problem 16, p.184](https://matstud.org.ua/texts/2005/24_2/24_2_173_191.pdf#page=12), in the negative. The conclusion fails for every prescribed largest atom strictly below one half. For injective probability convolutions on compact metrizable nondiscrete groups, the positive image is closed exactly when the convolution measure has an atom, and an atom of mass at least one half always suffices for the signed unit ball to have closed image.

## 1. The specific question and a counterexample on the circle

Write \(P=\{f\in L^1:f\ge0,\ \|f\|_1=1\}\) and \(B=\{f\in L^1:\|f\|_1\le1\}\). The printed Problem 16 asks whether \(TP\) closed implies that **\(T\)** is a semi-embedding. We assume injectivity throughout, as in the surrounding discussion; a semi-embedding here means an injective bounded linear map with \(TB\) norm closed. The preceding prose also describes an existential question about the target: whether the existence of an injection with closed positive image implies the existence of some semi-embedding into the same target. Our counterexample does not decide that different formulation: on its target \(L^1[0,1]\) the identity is a semi-embedding.

Use normalized Haar measure \(m\) on \(\mathbb T=\mathbb R/\mathbb Z\), so this is the usual nonatomic \(L^1[0,1]\). Let \(H=h\,m\) be the time-one heat probability, with even, strictly positive smooth density \(h\) and Fourier coefficients \(e^{-4\pi^2 k^2}\). Fix any \(0<a<1/2\). Set
\[
\mu=a\delta_0+a\delta_{1/2}+(1-2a)H,\qquad
Tf=\frac{d(\mu*(fm))}{dm}.
\]
This is positive and unital, preserves the integral, has norm one and preserves continuous functions. Symmetry of \(\mu\) gives reversibility for Haar measure. The transition kernel dominates \((1-2a)\min h\) times Haar measure. All multipliers
\[
\widehat\mu(k)=a(1+(-1)^k)+(1-2a)e^{-4\pi^2 k^2}
\]
are strictly positive. Fourier uniqueness gives injectivity, even on finite signed measures. The range contains the real trigonometric polynomials (or the complex ones in complex \(L^1\)), so is dense.

For \(f\ge0\), \(Tf\ge af\) almost everywhere. If \(f_n\in P\) and \(Tf_n\) converges in \(L^1\), the outputs are uniformly integrable, hence so are the \(f_n\). By Dunford–Pettis and weak sequential compactness there is a weakly convergent subsequence of \(f_n\). Its limit belongs to the weakly closed set \(P\), and \(T\) maps it to the prescribed norm limit. Thus \(TP\) is closed.

On the other hand, let \(f_n\) be nonnegative probability densities supported on arcs shrinking to 0, and put \(q_n=(f_n-f_n(\cdot-1/2))/2\). Then \(q_n\in B\), with the two atoms' contributions to \(Tq_n\) cancelling identically. Uniform continuity of \(h\) gives
\[
Tq_n\longrightarrow \frac{1-2a}{2}\bigl(h-h(\cdot-1/2)\bigr)
\]
uniformly. The limit is the convolution of \(\mu\) with \(\nu=(\delta_0-\delta_{1/2})/2\). Its sole finite-measure preimage is \(\nu\), by the nonvanishing multipliers, and \(\nu\) has no \(L^1\) density. Hence \(TB\) is not closed. This argument works for either scalar field.

## 2. Compact-group criterion and the sharp half-atom threshold

Let \(G\) be any compact metrizable group with normalized Haar measure \(m\), and let \(T_\mu\) denote injective left convolution on \(L^1(m)\) by a probability measure \(\mu\). We identify \(L^1\) functions with their densities as measures. For \(P,B\) as above,
\[
\begin{split}
\overline{T_\mu P}^{\,L^1}
 &=\{\mu*\nu:\nu\text{ a probability},\ \mu*\nu\ll m\},\\
\overline{T_\mu B}^{\,L^1}
 &=\{\mu*\nu:\|\nu\|_{\rm TV}\le1,\ \mu*\nu\ll m\}.
\end{split} \tag{1}
\]
Here the measures in the second formula are real signed or complex according to the scalar field. For the forward inclusions take a weak-* convergent subsequence of the bounded input measures, using compactness and metrizability of their weak-* ball. Convolution on the left by \(\mu\) is weak-* continuous: for a continuous test \(F\) on \(G\), the function \(y\mapsto\int F(xy)\,\mu(dx)\) is continuous. The norm limit of the outputs is thus \(\mu*\nu\). For the reverse inclusions take a continuous nonnegative normalized approximate identity \(\phi_n\) supported in shrinking neighborhoods of the identity. Each \(\nu*(\phi_n m)\) has a density, with total variation at most \(\|\nu\|_{\rm TV}\); it is a probability if \(\nu\) is one. Using associativity on the indicated side, the output equals \((\mu*\nu)*(\phi_n m)\), converging in \(L^1\) by continuity of right translations. The same approximate identity shows injectivity extends to all finite measures: if \(\mu*\nu=0\), injectivity on \(L^1\) gives \(\nu*(\phi_n m)=0\) for every \(n\); these approximate \(\nu\) weak-*.

If \(\mu\) has an atom of mass \(a>0\) at \(g\), any positive \(\nu\) with \(\mu*\nu\ll m\) is itself absolutely continuous, by \(\mu*\nu\ge a\delta_g*\nu\) and invariance of Haar measure. Conversely, if \(\mu\) is atomless and \(G\) nondiscrete, [Bisbas and Karanikas, *On the continuity of measures*, Applicable Analysis 48 (1993), Theorem 4.1](https://doi.org/10.1080/00036819308840147) ([author-posted full text](https://www.researchgate.net/publication/248757894_On_the_Continuity_of_Measures)) gives a nonzero singular continuous positive measure \(\nu\) with \(\mu*\nu\ll m\): apply their multiplier theorem to the singleton norm-compact family \(\{\mu\}\). The measure in their proof is a positive Riesz product; normalize it to a probability. This multiplier result generalizes the earlier abelian theorem of [Graham and MacLean, Studia Math. 66 (1980), 213–225](https://doi.org/10.4064/sm-66-3-213-225). The output is in the first closure in (1) but not in \(T_\mu P\) by measure injectivity. This proves the positive-image classification.

For the signed image, suppose \(a\ge1/2\), write \(\mu=a\delta_g+\beta\) with \(\beta\) positive, \(\|\beta\|_{\rm TV}=1-a\), and consider \(\mu*\nu\ll m\). Decompose \(\nu=\nu_{\rm ac}+\nu_{\rm s}\) with respect to \(m\). Convolution of \(\nu_{\rm ac}\) by \(\mu\) is absolutely continuous; taking the singular part of the remaining convolution gives
\[
(\beta*\nu_{\rm s})_{\rm s}=-a\delta_g*\nu_{\rm s}.
\]
Consequently
\[
a\|\nu_{\rm s}\|_{\rm TV}
=\|(\beta*\nu_{\rm s})_{\rm s}\|_{\rm TV}
\le \|\beta*\nu_{\rm s}\|_{\rm TV}
\le (1-a)\|\nu_{\rm s}\|_{\rm TV}.
\]
If \(a>1/2\), this forces \(\nu_{\rm s}=0\). If \(a=1/2\), equality in the first inequality and additivity of total variation across the absolutely continuous and singular parts imply that \(\beta*\nu_{\rm s}\) is purely singular. The displayed singular-part identity is then the complete measure identity, giving \(\mu*\nu_{\rm s}=0\). Measure injectivity again gives \(\nu_{\rm s}=0\). The second part of (1) proves closedness of \(T_\mu B\). Section 1 proves sharpness for every value of the largest atom below \(1/2\), even among the listed reversible circle convolutions. This is a universal sufficient mass threshold, not a claim that every smaller-atom convolution fails.

## 3. Relation to prior weak embeddings

The 2005 problem notes the earlier work of [Bourgain and Rosenthal (1983)](https://doi.org/10.1016/0022-1236(83)90080-0); the question answered above is the exact same-operator formulation in the accessible 2005 source. No claim is made about the existential formulation or the exact wording of the earlier paper. [Mykhaylyuk and Popov, *Weak embeddings of \(L^1\)*, Houston J. Math. 32 (2006), Examples 3.4 and 4.3](https://citeseerx.ist.psu.edu/document?doi=5ecb27e54d2b1cbb9bf11ab6809fea95f07b8572&repid=rep1&type=pdf) already distinguished \(G_\delta\)-, sign- and semi-embeddings, which are different implications. In particular their sign-embedding counterexample in Example 4.3 has a positive part in the kernel of the projection onto which it acts as identity, and is not a closed-positive-image example. To see this, in their notation \(T=Q+S(I-Q)\) for a projection \(Q\), and a compact injection \(S:\ker Q\to\ker Q\); \(Q\) of the output is \(Q\) of the input. The positive unit-mass slice in \(\ker Q\) is an affine copy of the probability densities on a nonatomic interval. Its image under \(S\) is relatively compact and cannot be closed: otherwise it would be a nonempty compact convex set with no extreme points, since an affine injection preserves extremality. If \(TP\) were closed this image would be the closed intersection \(TP\cap\ker Q\), a contradiction. Their result and the general multiplier theorem above are credited, rather than treated as new separates.
