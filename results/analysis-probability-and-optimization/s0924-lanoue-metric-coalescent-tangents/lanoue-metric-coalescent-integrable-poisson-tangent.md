# Lanoue Open Problem 4: a Poisson tangent for integrable power rates

[Lanoue, *The Metric Coalescent* (2014), §10.2, Open Problem 4, printed p. 58](https://arxiv.org/pdf/1406.1131#page=58) asks for a translation-invariant marked Poisson tangent at small times in the square. We prove that tangent in any dimension for the integrable power rates, allowing nonconstant continuous initial spatial densities and giving the intensity by an exact equation. This is a positive regime different from the [published \(\alpha>d\) non-Poisson obstruction and tangent](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/5902a5764cc471c9298dd1a5e0ec3f13da9efa72); no result from that obstruction is repeated here.

**Theorem.** Let \(D=[0,1]^d\), \(d\ge1\), and let \(\mu_0(dx)=h(x)\,dx\) be a probability measure on \(D\), with \(h\) continuous on \(D\). Use \(\phi(r)=r^{-\alpha}\) for \(0<\alpha<d\). For every interior \(s_0\) with \(h(s_0)>0\), the marked process
\[
\Xi_t=\sum_{x:\mu_t(\{x\})>0}
   \delta_{\left((x-s_0)t^{-1/d},\ \mu_t(\{x\})/t\right)}
\]
converges in law in the vague topology on \(\mathbb R^d\times(0,\infty)\) to a nonzero Poisson point process of intensity \(da\,\eta_{s_0}(dw)\). The mark intensity is finite on compact subsets of \((0,\infty)\), is determined by the tree moments (3)–(4), and its size-weighted Laplace transform obeys (6). In fact \(\eta_{s_0}((0,\infty))<\infty\) for Lebesgue-a.e. \(s_0\) (the proof does not require or assert finiteness of the total intensity at every \(s_0\)). This is exactly the proposed spatial-plus-mass scaling and nonempty Poisson conclusion for the indicated rates when \(d=2\).

## 1. Sampling identity and forest sandwich

Use the ordered infinite-token representation [Lanoue §§2.1 and 3.3, especially Lemma 3.4](https://arxiv.org/pdf/1406.1131#page=22). The spatial positions of the first \(k\) tokens at time \(t\), conditional on \(\mu_t\), are iid samples from \(\mu_t\) by the conditional paintbox identity of Lemma 3.4. On the other hand, their positions can be evaluated using only the first \(k\) initially iid samples from \(h\,dx\) and the clocks between them, because higher labels have no effect on lower token paths. Initially these \(k\) sites are distinct almost surely. Their first meeting clocks are independent exponentials conditional on their initial sites, at rates \(|x-y|^{-\alpha}\).

For \(j\ge1\), fix positive integers \(k_1,\ldots,k_j\), put \(k=\sum k_i\), and group the first \(k\) tokens into specified blocks \(G_i\) of sizes \(k_i\). Write \(r_i=\min G_i\). Given bounded continuous compact spatial test functions \(f_i\ge0\), the marked factorial-moment expression
\[
 \mathbb E \sum_{(a_i,w_i)\in\Xi_t,\ {\rm distinct\ sites}}
      \prod_{i=1}^j f_i(a_i)w_i^{k_i}                                      \tag{1}
\]
equals \(t^{-k}\) times the expectation that the specified token groups have exactly their given final partition, tested by \(\prod_i f_i((\xi_{r_i}-s_0)t^{-1/d})\). Indeed the surviving owner of a block must have its smallest label and retain its original site; iid conditional sampling gives precisely the ordered sum in (1).

For such a partition each valid history has a merger forest of \(k-j\) edges, with one tree on each \(G_i\), oriented to its least label with parents always smaller than children. A particular tree \(T\) is realized only if its designated clocks occur before \(t\) and child clocks precede their parent's own death clock. Conversely, these requirements suffice if all nonforest clocks exceed \(t\): both designated endpoints are then alive when their clock rings, and no other merger can intervene. This also shows why clock inequalities relative to the root's children do not require an order among siblings. Let \(\theta(T)\in(0,1]\) be the Lebesgue volume of this ancestral-order region for the \(|T|-1\) edge times scaled to \([0,1]\) (one if the tree is a singleton). Thus probabilities for the fixed forest are squeezed by the integral over the ancestral-order region with density
\[
 \prod_{\{u,v\}\in T_{\rm all}}t\,|x_u-x_v|^{-\alpha}
        e^{-t \tau_{uv}|x_u-x_v|^{-\alpha}}\,d\tau_{uv};
 \tag{2}
\]
for a lower bound additionally multiply by \(\exp(-t\sum_{e\notin T_{\rm all}}|x_{e_1}-x_{e_2}|^{-\alpha})\). Distinct lower events are disjoint. These are finite forest bounds at fixed \(k\); no random graph independence is asserted after conditioning on an accepted merger history.

## 2. Tree asymptotics and uniform moments

For a fixed block rooted at \(x\) define
\[
 m_k(x)=h(x)\sum_{T\text{ on }[k]}\theta(T)
      \int_{D^{k-1}}\prod_{i=2}^{k}h(x_i)
            \prod_{\{u,v\}\in T}|x_u-x_v|^{-\alpha}\prod_{i=2}^k dx_i,
 \qquad x_1=x.                                                          \tag{3}
\]
The sum runs over the increasing rooted trees above; \(m_1(x)=h(x)\). Its value is independent of actual rank labels provided their relative order is the same. The kernel has uniformly bounded row integral on bounded domains, since \(\alpha<d\). For each forest in (1), change its root coordinates to \(x_{r_i}=s_0+t^{1/d}a_i\), giving factor \(t^j\); other vertices are integrated in root-relative spatial coordinates, i.e. translate the entire \(i\)-th tree by \(-t^{1/d}a_i\). Its internal edge distances are unchanged. The \(k-j\) clock factors \(t\) in (2) cancel the remaining \(t^{-k+j}\). With spatial test supports fixed all tree vertices after translation lie in a common bounded box for small \(t\). The product of its internal inverse-power kernels is integrable over nonroot positions uniformly with roots fixed at \(s_0\): integrate leaves one at a time, using the uniform row bound. This is a common dominating function after translation, independent of the scaled root positions in the tested support. Spatial densities and indicator functions of \(D\) converge a.e.; the root is interior.

Every nonforest clock has \(t\,|x_u-x_v|^{-\alpha}\to0\) a.e. in these integrations. If at least one endpoint is a nonroot, their untranslated fixed limit positions are different except on a spatial null set. If the endpoints are roots of distinct groups and \(a_i\ne a_{i'}\), the rate multiplied by \(t\) is \(t^{1-\alpha/d}|a_i-a_{i'}|^{-\alpha}\to0\). Exact equality of two scaled roots is a null set of the root integral; arbitrarily close scaled roots require no pointwise bound as the same integrable forest domination holds over the entire product of root windows. The sandwich therefore has limit
\[
 \lim_{t\downarrow0}(1)=
    \prod_{i=1}^j \left[m_{k_i}(s_0)\int_{\mathbb R^d} f_i(a)\,da\right].
 \tag{4}
\]

Here are uniform bounds for transferring (4) from monomial to arbitrary mark tests. Write \(Z_t(W)=t^{-1}\mu_t(s_0+t^{1/d}W)\) for a bounded Borel \(W\). In the event that all \(k\) sampled tokens end in the same spatial window (not necessarily the same site), their forest has some number \(j\) of roots there and \(k-j\) needed clocks. Bounding each root density integral by \(t\,\|h\|_\infty |W|\), and each edge integral by \(t M\), where \(M=\sup_{x\in D}\int_D |x-y|^{-\alpha} h(y)dy<\infty\), gives
\[
  \sup_{0<t\le1}\mathbb E[Z_t(W)^k]\le k!\,\max(\|h\|_\infty |W|,M)^k.        \tag{5}
\]
For the edge bound use \(1-e^{-t\phi}\le t\phi\) and integrate leaves first; we have dropped all time-order constraints. At most \(k!\) forests are possible, since each label \(i\) either is a root or chooses one of its \(i-1\) smaller parents. In particular the local mass has a uniform exponential moment at a sufficiently small positive parameter. Similarly \(m_k(x)\le h(x)(k-1)!M^{k-1}\), since a rooted tree has \((k-1)!\) possible parent lists and \(\theta(T)\le1\).

## 3. Identification of the marked Poisson limit and its intensity equation

For \(x=s_0\), fix a single nonnegative spatial cutoff with integral one. The finite mark measures obtained by weighting each atom by its mass \(w\) in expected marked counts under this spatial cutoff have moments of order \(p\ge0\) converging to \(m_{p+1}(x)\) by (4). They are tight on \([0,\infty)\); the higher uniform moments in (5) ensure passage of every moment. The limit is unique by exponential moment determinacy, since \(m_{p+1}(x)\le h(x)p!M^p\). Denote it by \(\nu_x\), of mass \(h(x)\). Define \(\eta_x(dw)=w^{-1}\nu_x(dw)\) for \(w>0\); even a possible atom at zero of the size-weighted law does not enter the marked intensity on \((0,\infty)\). Nontriviality follows from \(m_2(x)=h(x)\int_D K(x,y)h(y)dy>0\), and local finiteness from \(\eta_x([\epsilon,\infty))\le h(x)/\epsilon\). Here and below \(K(x,y)=|x-y|^{-\alpha}\).

For several spatial cutoffs \(f_i\), perform the same step on the joint finite expected mark measures in the ordered distinct-site sum, weighting by \(\prod_i w_i\). Their mixed moments converge by (4) with exponents \(k_i\ge1\), and match the product of the corresponding \(\nu_x\) measures multiplied by \(\prod_i\int f_i\). These measures are again moment determinate and the moments pass, by (5): the exponential weight at small parameter in \(\sum_i w_i\) and any fixed polynomial are bounded in expectation using \(Z_t(W)\) for a common containing \(W\). Thus their joint weak limits are the asserted finite products. Dividing a compact positive-mark test by \(w\) is now harmless. Approximation by sums of continuous spatial/mark product functions on common compacts shows that *all* factorial moment measures of \(\Xi_t\) converge on compact continuous tests to powers of \(da\,\eta_x(dw)\). The approximation error is bounded by the uniform expected weighted or unweighted factorial count from (5), since the mark windows are bounded away from zero.

To check this implies point-process convergence, counts on any compact are bounded by \(Z_t(W)/\epsilon\) if its minimum mark is \(\epsilon>0\). This gives tightness of locally finite counting measures in the vague topology by compact exhaustion, and uniform exponential count moments on each compact. On a convergent subsequence the factorial moments pass by uniform integrability (factorial sums of compact continuous tests are continuous in vague count convergence, by inclusion–exclusion over repeated atoms). The limit is the Poisson process with the asserted intensity: factorial moments give the ordinary mixed moments of finitely many compact test integrals, and the exponential bound determines their laws, which agree with those of the Poisson process. This proves the theorem.

The original problem also seeks an intensity equation. Set \(g_x(u)=\int_{[0,\infty)}e^{-uw}\nu_x(dw)\), \(f_x(u)=\int_0^u g_x(v)dv\). For any \(x\) with \(h(x)=0\) the moments and \(\nu_x\) are zero; the construction also applies to those interior points. Then
\[
 u\,\partial_u g_x(u)=-g_x(u)\int_D K(x,y)f_y(u)\,dy,\qquad
 g_x(0)=h(x),\qquad f_x(0)=0.                                             \tag{6}
\]
To verify, let \(m_k(x;s)=s^{k-1}m_k(x)\), the ordered-tree integral with clock times in \([0,s]\). Differentiate in \(s\): the final merger joins a block of size \(a\) containing rank one and a block of size \(k-a\) destined to lose. There are \(\binom{k-1}{a-1}\) such label splits. The root of the losing block is integrated against \(K(x,y)\); each subtree has precisely its own admissible time-order integral below \(s\). Thus
\[
 \partial_s m_k(x;s)=\sum_{a=1}^{k-1}\binom{k-1}{a-1}
          m_a(x;s)\int_D K(x,y)m_{k-a}(y;s)\,dy.
\]
Expand \(g_x(su)=\sum_{n\ge0}(-u)^n m_{n+1}(x;s)/n!\) and
\(s^{-1}f_x(su)=\sum_{b\ge1}(-1)^{b-1}u^b m_b(x;s)/b!\), first near \(u=0\), where the stated factorial bounds give convergence uniformly in spatial coordinates. The recursion is exactly \(\partial_s g_x(su)=-g_x(su)\int K(x,y)s^{-1}f_y(su)\,dy\); take \(s=1\). The identity extends to all \(u>0\) by holomorphic continuation in \(\Re u>0\); the Laplace functions are analytic there, as is \(f_x(u)=\int (1-e^{-uw})/w\,\nu_x(dw)\) with the value \(u\) at \(w=0\), uniformly locally bounded in \(x\) by \(\|h\|_\infty |u|\) in this half-plane. Measurability in \(x\) follows from the measurable moment formula and uniqueness (or from the limits of averaged marked laws above). Thus (6) is an exact characterization in the given exponential-moment class, not a mean-field assumption.

For completeness, the size-weighted measure has no atom at zero. For \(u\ge1\), the integral in (6) is bounded below by \((\sqrt d)^{-\alpha}\int_D f_y(1)\,dy>0\), since \(f_y(1)>0\) wherever \(h(y)>0\). Thus (6) bounds \(g_x(u)\) by a constant times a strictly negative power of \(u\). Its limit is \(\nu_x(\{0\})=0\).

**Total mark intensity a.e.** The compact cube initial space and positive minimum pair rate \(m=(\sqrt d)^{-\alpha}\) give \(\mathbb E\#\operatorname{supp}\mu_t\le1+2/(mt)\) by the Kingman death comparison from finite inputs and Fatou (the number of positive support points is lower semicontinuous). For a fixed nonnegative spatial test of integral one, integrate its expected count of atoms with any continuous compactly supported mark test \(0\le b(w)\le1\), over all centers \(s_0\in D\). Fubini bounds the result by \(t\,\mathbb E\#\operatorname{supp}\mu_t\), because integrating the spatial factor for each atom contributes at most \(t\). The factorial-moment convergence already proved gives expectation convergence at each interior center for this compactly supported mark test. Apply Fatou and then monotone convergence along mark cutoffs to obtain \(\int_D \eta_x((0,\infty))dx\le 2/m\). The Poisson statement at every specified interior point uses local finiteness on the mark space and does not require that this averaged estimate imply pointwise total finiteness.

**Priority.** Original OP4 asks a nonempty marked Poisson tangent and an intensity equation, without specifying a power or exponent; the present statement proves it for the entire range \(0<\alpha<d\), with continuous absolutely continuous initial laws. Lanoue's finite-rank lookdown, paintbox and total-death comparison are credited. Targeted searches for Lanoue's OP4, integrable powers and tree-moment tangent, together with inspection of the preceding \(\alpha>d\) result, found no overlap with this positive regime. The critical \(\alpha=d\) logarithmic scale is not part of this note.