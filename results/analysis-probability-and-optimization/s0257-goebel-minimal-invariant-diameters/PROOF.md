# Arbitrarily small minimal invariant sets without a fixed point: Goebel's Question 1 (1998)

[Goebel, *Properties of Minimal Invariant Sets for Nonexpansive Mappings*, TMNA **12** (1998), p. 372, Question 1](https://www.tmna.ncu.pl/static/files/v12n2-10.pdf#page=6) ([author copy](https://www.carmamaths.org/brailey/Research_papers/KAZ.pdf#page=6)) asks: “For weakly compact \(C\), does \(g(C,T)=0\) imply that \(T\) has fixed point in \(C\)?” Here \(C\) is convex and of diameter one, \(T:C\to C\) is nonexpansive, and \(g(C,T)\) is the infimum of the diameters of the nonempty minimal closed convex \(T\)-invariant subsets. The question is restated in [Goebel–Sims, *More on minimal invariant sets for nonexpansive mappings*, 2001, §3](https://www.carmamaths.org/brailey/Research_papers/Minset.pdf#page=8); their Example 5 reproduces Prus's construction without weak compactness. We give a negative answer in ordinary \(L^1\), with \(T\) even an isometry onto its image. The stronger, different Question 2 about \(\sup_T g(C,T)=0\) is not answered here.

Work in real \(L^1([0,1]_x\times[0,1]_u)\) with product Lebesgue measure. Let \(r_n\) be independent Rademacher functions of \(x\) and choose \(0<\epsilon_n<1/2\) tending to zero. Set
\[
 m_n(x)=\tfrac12+(\tfrac12-\epsilon_n)r_n(x),\qquad
 \mathcal M=\left\{\tfrac12+\sum_{n\ge1}\lambda_n(\tfrac12-\epsilon_n)r_n:
           \lambda_n\ge0,\ \sum_{n\ge1}\lambda_n\le1\right\}.
\]
This is a nonempty weakly compact convex subset of \(L^1([0,1]_x)\). To see compactness, the set of coefficient sequences is compact for coordinate convergence, since each partial-sum constraint is closed in \([0,1]^{\mathbb N}\). For each \(L^\infty\) test function \(g\), \(\int g r_n\to0\) by orthonormality in \(L^2\); the tail of the corresponding pairing with the series is uniformly bounded by \(\tfrac12\sup_{n>N}|\int g r_n|\). Thus the map from coefficients to profiles is weakly continuous. For each profile \(m\) with coefficients \(\lambda_n\), pointwise almost everywhere
\[
 \delta\le m\le1-\delta,\qquad
 \delta=\tfrac12(1-\sum_n\lambda_n)+\sum_n\lambda_n\epsilon_n>0 .
 \tag{1}
\]
Indeed, either some mass is left over in the first term or at least one coefficient in the second term is positive.

Write \(\mu(F)(x)=\int_0^1 F(x,u)\,du\). The set
\[
 C=\{F:0\le F\le1,\ \mu(F)\in\mathcal M\}
\]
is weakly compact and convex: the order interval is uniformly integrable and weakly closed, while \(\mu\) is bounded linear and \(\mathcal M\) weakly closed. It has diameter one, since the functions \(1_{\{u<1/2\}}\) and its complement both belong to the profile-\(1/2\) fiber and are at distance one.

Use [Alspach's isometry](https://www1.claremontmckenna.edu/pages/faculty/MONeill/Math%20138/papers138/Alspach.pdf#page=2) on each \(u\)-section independently, rescaled to the order interval \([0,1]\). Write \(a(z)=\min(2z,1)\), \(b(z)=\max(2z-1,0)\), and let
\[
 (TF)(x,u)=
 \begin{cases}
 a(F(x,2u)),& 0\le u<1/2,\\
 b(F(x,2u-1)),& 1/2\le u\le1.
 \end{cases}
\]
Since \(a+b=2\,\mathrm{id}\), \(T\) preserves the profile. Since both scalar maps are nondecreasing, \(|a(z)-a(w)|+|b(z)-b(w)|=2|z-w|\); changing variables in the two halves proves that \(T\) is an isometry on \(C\).

If \(TF=F\), for almost every \(x\) the section \(\varphi=F(x,\cdot)\) is fixed. The change in its integrated square is
\[
 \int_0^1\left(\tfrac12[a(\varphi)^2+b(\varphi)^2]-\varphi^2\right)\,du
 =\tfrac14\int_0^1[a(\varphi)-b(\varphi)]^2\,du =0 .
\]
Thus \(\varphi\) is binary, since \(a(z)=b(z)\) only at \(0\) and \(1\). On binary functions \(T\) acts by composition with doubling modulo one in \(u\). A fixed binary function is therefore constant almost everywhere: its average over every dyadic interval equals its global average by invariance under the corresponding iterate of doubling, and dyadic differentiation gives the assertion. This makes \(\mu(F)\) binary almost everywhere, contradicting (1). There is no fixed point.

Finally, the exact fiber \(D_n=\{F\in C:\mu(F)=m_n\}\) is nonempty (it includes \(F(x,u)=m_n(x)\)), convex, weakly compact and invariant. Given \(F,G\in D_n\), for almost every \(x\) the integral \(\int_0^1 |F(x,u)-G(x,u)|\,du\) is at most \(2\epsilon_n\): where the mean is \(\epsilon_n\), bound by the sum of the two sections, and where the mean is \(1-\epsilon_n\), use their complements. Hence \(\operatorname{diam}D_n\le2\epsilon_n\). Each \(D_n\) contains a minimal nonempty norm-closed convex invariant set, by Zorn and weak compactness (a nested family of such sets has nonempty weakly closed invariant intersection). Minimality there implies minimality in \(C\). Their diameters tend to zero, proving \(g(C,T)=0\).

**Priority.** The one-variable splitting map is exactly Alspach's 1981 construction. Using a weakly compact, non-binary set of varying conditional means is the new step: profile \(\epsilon\) or \(1-\epsilon\) uniformly bounds each selected fiber's diameter without letting any binary profile into the ambient set. Prus's earlier example in Goebel–Sims uses a closed convex ambient set that is not weakly compact. Day–Lennard's 2010 characterization of the minimal invariant sets for the original one-variable Alspach map holds for its individual scalar means. A focused literature search for the exact 1998 weakly compact question and the Prus example found no later same-scope solution; this priority check is not a claim about all of the contemporary fixed point literature.
