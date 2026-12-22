# Correlated redundancy with exact product form: Marshall–Olkin shocks and matroid coverage

Proposed proof, not externally refereed. [Gardner (2022), *Correlation in redundancy systems*, Questions 1–3](https://kgardner.people.amherst.edu/papers/gardner_questa_100views.pdf) asks for mean response time, an optimum replication degree, and the stability region when replica sizes are correlated. For nonpreemptive FCFS cancel-on-complete service with [Marshall–Olkin correlated exponential effort requirements](https://doi.org/10.1080/01621459.1967.10482885), we give an exact criterion for the usual order-independent queue law and its stability region. For one job-wide shock plus per-server independent shocks, the criterion is precisely the matroid exchange axiom for coverage closure, and every loopless matroid occurs. For any exchangeable Marshall–Olkin law, uniform redundancy on all but one of \(k\) servers is exactly solvable. Comparing replication on one, all but one, and all servers gives a load-dependent phase diagram, which exhausts all choices at \(k=3\). This is a model-specific answer, not a general result on correlated replica distributions or an optimization over queue disciplines.

## 1. The queue is word-Markov

There are finitely many classes \(i\), with independent Poisson arrival rates \(\lambda_i>0\) and nonempty compatible server sets \(S_i\). Servers work at unit speed, one copy at a time in order of job arrivals to that server, and cancel all other replicas once one replica from a job completes. For each job of class \(i\) sample independent exponential thresholds \(E_D\) of rates \(\theta_{i,D}\ge0\), one per nonempty \(D\subset S_i\); a rate-zero threshold is \(+\infty\). Its effort requirement at server \(s\in S_i\) is \(\min_{D\ni s}E_D\). Threshold families are independent across jobs and independent of arrivals. Assume the total shock rate at a fully active job is positive for each class.

For each shock \(D\), its effective service clock starts when the job first enters service at any server in \(D\). Indeed, while this job stays present, every started copy remains in service and increases its attained effort at speed one. The maximum attained effort inside \(D\) therefore increases at speed one from the first such start, and it is exactly this maximum that must reach \(E_D\) for the \(D\)-shock to complete the job. A threshold is unexposed until that first start. At any transition time, the running clocks' residuals are independent exponentials of their original rates, by competing exponential clocks and lack of memory; unexposed thresholds remain independent and fresh because scheduling reads only arrivals and observed completions. Inductively one can thus generate the exact marginal queue dynamics with independent clock races between consecutive arrivals/departures, without reading any future mark. It is essential here that this is nonpreemptive and unit speed, and that the clocks measure service effort rather than absolute calendar lifetimes.

The list \(w=(i_1,\ldots,i_n)\) of present jobs in their arrival order determines all active copies: \(R_j=S_{i_j}\setminus \bigcup_{\ell<j}S_{i_\ell}\) are the servers serving job \(j\). Its departure intensity is
\[
 f_{i_j}(R_j),\qquad f_i(R)=\sum_{D\subset S_i:\,D\cap R\ne\varnothing}\theta_{i,D}.
 \tag{1}
\]
Arrivals append and departures delete a single letter. Thus the word process is Markov, with the intensity at a position depending on its own class and only the **set** of preceding classes. Write \(m(w)=\sum_j f_{i_j}(R_j)\) for total departure rate. A departure rate is a prefix increment of \(m\), whether or not it is order independent.

## 2. Exact local criterion and order-independent stability

For a union \(U=\bigcup_{i\in F}S_i\) of an arbitrary family of classes, and any two classes \(i,j\), put \(R=S_i\setminus U\), \(T=S_j\setminus U\). The order-independence criterion is exactly
\[
 f_i(R)+f_j(T\setminus R)=f_j(T)+f_i(R\setminus T).
 \tag{2}
\]
Necessity follows by appending \(i,j\) in the two orders after a word of classes \(F\). Sufficiency follows by comparing adjacent transpositions: nothing before those positions changes, their contributions agree by (2), and nothing after them changes because the union used for the suffix is the same. Repeating a class after its first occurrence adds no servers, so when (2) holds the total rate is a positive nondecreasing function \(M(F)\) of the distinct-class set \(F\) for nonempty \(F\).

For completeness, (2) is also necessary for the **usual ordered-prefix product** with factors \(m(w_1\cdots w_j)^{-1}\) to be stationary for every sufficiently small positive arrival vector, even if one initially allows these factors to be order-dependent. Put \(\Phi(w)=\prod_j m(w_1\cdots w_j)^{-1}\). Cancel append balance against total-departure outflow as in the [standard order-independent queue equations](https://arxiv.org/pdf/2009.12299#page=6). Comparing the independent arrival rates then gives deletion partial balance for each output word \(c\) and removed class \(i\). For \(c\) of length \(n\ge1\), write \(d_p\) for the insertion of \(i\) in position \(p\), and use a superscript minus for deletion of the last letter of a word. The term for appending \(i\), at \(p=n+1\), is \(\Phi(c)-\Phi(c^-)/m(c,i)\). The other terms give
\[
 \frac1{m(c,i)}=\sum_{p=1}^{n}\frac{a_p}{m(d_p)},\qquad
 a_p=\frac{\Phi(d_p^-)\Delta_p m(d_p^-)}{\Phi(c^-)},\qquad
 \sum_{p=1}^{n}a_p=1.
 \tag{3}
\]
The last identity is the shorter deletion partial balance for \((c^-,i)\); the prefix increment does not depend on the deleted last letter \(c_n\). Also \(a_1>0\) because every full-service singleton has positive rate. On all permutations of a fixed \((n+1)\)-multiset, (3) says \(1/m\) is a weighted mean, always with a positive term for moving its last letter to the front. At a maximizing word, iteration shows that all of its cyclic rotations maximize \(1/m\). Inductively suppose order independence up to length \(n\) (automatic at length one). Then \(m\) at length \(n+1\) depends only on the last letter and the full multiset: the earlier total is symmetric by induction, and the last contribution depends only on the preceding class union. Rotations of the maximizing word have every possible last letter, so all its permutations have equal total rate. This proves the induction and (2). Small arrival vectors do give summable candidate weights even before symmetry, because \(m(w)\) is bounded below at nonempty words by the first job rate, uniformly over its class. This necessity is for the ordinary prefix law uniformly over arrival rates, not a claim excluding every possible invariant distribution or a coincidence at an isolated rate vector.

When (2) holds, the standard order-independent theorem gives stationary mass proportional to \(\prod_{j=1}^n\lambda_{i_j}/M(\{i_1,\ldots,i_j\})\). There is a short explicit check of its normalizer and stability regime:
\[
 Z=1+\sum_{r=1}^{|I|}\;\sum_{i_1,\ldots,i_r\text{ distinct}}\;
        \prod_{j=1}^r\frac{\lambda_{i_j}}{M(F_j)-\lambda(F_j)},\qquad
 F_j=\{i_1,\ldots,i_j\},\quad
 \lambda(F)=\sum_{i\in F}\lambda_i .
 \tag{4}
\]
Indeed, classify words by the order of their first distinct letters. After \(i_j\) is first added and before the next new letter, sum over any word from \(F_j\), a geometric series in \(\lambda(F_j)/M(F_j)\). This also shows that the sum is finite **if and only if** every nonempty \(F\) satisfies \(\lambda(F)<M(F)\): any violating \(F\) can be reached as the first distinct classes, and its geometric series diverges. The word chain is irreducible (append any word from empty; repeatedly depart its first job to get back) and nonexplosive (birth rate finite and each departure reduces length). Its positive recurrence is therefore exactly finiteness of the standard invariant measure. Under these strict inequalities the mean number of class \(i\) jobs is \(\lambda_i\partial_{\lambda_i}\log Z\), and the mean response time of that class is \(\partial_{\lambda_i}\log Z\) by Little's law. These derivatives exist on the open stability domain by the finite formula.

## 3. One shared shock: exactly matroid closures

Assume one class-independent job-wide shock of rate \(\theta>0\) and independent per-server shocks of rates \(\nu_s\ge0\), with \(f_i(R)=\sum_{s\in R}\nu_s+\theta 1_{\{R\ne\varnothing\}}\). For singleton-compatible jobs this means adding the two hazards on that singleton. Independent-server contributions always telescope to the covered server mass. For two new nonempty residual sets, the job-wide contribution in (2) agrees in both orders exactly when
\[
 R\subseteq T\quad\Longleftrightarrow\quad T\subseteq R .
\]
If at least one residual is empty, the two orders always agree. Define \(\operatorname{cl}(F)=\{i:S_i\subseteq\bigcup_{j\in F}S_j\}\). This is extensive, increasing, and idempotent, since adding all currently contained sets does not increase their union. The displayed condition for nonempty residuals is exactly the exchange axiom: for \(i,j\notin\operatorname{cl}(F)\), if \(i\in\operatorname{cl}(F\cup\{j\})\), then \(j\in\operatorname{cl}(F\cup\{i\})\). Hence the system is order independent if and only if this is a matroid closure. It has no loops because every \(S_i\) is nonempty. In this case every greedy scan discards exactly the classes already in the closure of the retained ones; the retained classes form a basis of \(F\), so
\[
 M(F)=\sum_{s\in\bigcup_{i\in F} S_i}\nu_s+\theta\,\operatorname{rank}(F).
 \tag{5}
\]
This gives the full stability and mean-response formulas in (4) for this family.

Every finite loopless matroid of positive rank can be represented: take a server for each matroid hyperplane \(H\), and make \(S_i\) the servers \(H\) not containing \(i\). Then \(S_i\subseteq\bigcup_{j\in F}S_j\) if and only if every hyperplane containing \(F\) also contains \(i\), which is equivalent to \(i\) being in the matroid closure of \(F\). The latter assertion follows by extending a basis of \(F\), together with \(i\) if \(i\) is not spanned, to a full basis, and taking the hyperplane spanned by that basis with \(i\) deleted. In particular \(S_i\ne\varnothing\). With \(\theta=0\) there is of course no restriction on the compatibility sets; the ordinary independent exponential model is the known coverage-rate case.

## 4. The exact uniformly subfull redundancy law

Now use \(k\ge2\) identical unit-speed servers, choose uniformly a compatible subset of cardinality \(d\) for each job, and use exchangeable Marshall–Olkin thresholds so an active set of size \(r\) has departure rate \(f(r)\). One can use one common exchangeable law on all \(k\) potential replicas and take its marginal on the chosen subset: for nonnegative per-subset rates \(\theta_m\) on shocks of size \(m\), this gives
\[
 f(r)=\sum_{m=1}^k\theta_m\left[\binom{k}{m}-\binom{k-r}{m}\right],
 \qquad 0\le r\le k .
 \tag{6}
\]
The increments are nonnegative and nonincreasing; equivalently the marginal hazard gain from an additional active replica counts only shocks which hit it and none of the previously active ones.

Take \(d=k-1\). Set \(a=\sum_i\lambda_i\) for the *total* arrival rate, \(A=f(k-1)>0\), \(b=f(1)>0\), \(B=A+b\), \(u=a/(kA)\), and \(v=a/B\). All \(k\) classes have rate \(a/k\). In a word with one distinct class, the oldest job has intensity \(A\) and all others zero. At the first differing class, the unique server not covered by the oldest class supplies additional completion rate \(b\). No later class contributes beyond that prefix. Thus \(M(F)=A\) for \(|F|=1\), and \(M(F)=B\) for \(|F|\ge2\), so (4) or the following sum gives exact stability \(a<B\) (then \(u<1\)). For all-one-class words of length \(r\ge1\) the total weight is \(k u^r\). For words with initial run length \(r\) and a later differing class, multiply this weight by \((1-1/k)v\) for that class and \(v^s\) for a tail of length \(s\). Consequently
\[
 Z(a)=\frac{1-v+(k-1)u}{(1-u)(1-v)},\qquad
 \mathbb E z^N=\frac{Z(az)}{Z(a)}.
 \tag{7}
\]
In fact the number of jobs is the sum in distribution of two independent zero-based geometric variables with ratios \(u,v\) and an independent Bernoulli with odds \((k-1)u-v\); these odds are nonnegative since \(A\le(k-1)b\). With \(P=kA\) and \(h=(k-1)/P-1/B\), the exact mean response time is
\[
 T_{k-1}(a)=\frac{d}{da}\log Z(a)
       =\frac{1}{P-a}+\frac{1}{B-a}+\frac{h}{1+ah}.
 \tag{8}
\]
Here Little's law gives \(\mathbb EN/a\), equal to the logarithmic derivative. For \(2\le d\le k-2\), genuinely correlated exchangeable shocks instead prevent the standard order-independent law: after a prefix with one \(d\)-set \(U\), choose two further classes with residuals \(\{x\}\) and \(\{x,y\}\), possible because \(d\ge2\) and at least two servers lie outside \(U\). The two additional total hazards in opposite orders are \(2 f(1)\) and \(f(2)\). Their difference is the total shock rate of subsets containing both \(x,y\), positive if a shock size at least two has positive rate. The queue is still the Markov word process of §1. No assertion for its unrestricted stationary distribution or stability is made here.

## 5. Optimal degree for three servers and comparison at every \(k\)

For the coherent law (6), \(d=1\) splits independently among \(k\) single servers of rate \(b\); \(d=k\) synchronizes FCFS service across all copies, giving a single queue of rate \(F=f(k)\). Put \(C=kb\). Their mean response times are \(T_1(a)=k/(C-a)\) and \(T_k(a)=1/(F-a)\); take an expression to be \(+\infty\) at or beyond its stability boundary.

Suppose \(k\ge3\), some shock size at least two has positive rate, and the model is not pure job-wide shocks. Then \(A>b\), \(F<B<C\le P\), and \(h>0\). Write \(\alpha=F-A\ge0\); it is precisely the singleton-shock rate. The ratio \(T_{k-1}/T_k=(F-a)T_{k-1}(a)\) strictly decreases on \((0,F)\), as each term from (8) has strictly negative derivative there. It starts at \(F/A\) and tends to zero. Thus there is a unique threshold \(a_L\) where \(k-1\) first beats \(k\), with \(a_L=0\) when \(\alpha=0\). For \(R=T_{k-1}/T_1\), direct differentiation gives
\[
 k(B-a)^2R'(a)
 =C-B-(P-C)\left(\frac{B-a}{P-a}\right)^2
       -h(1+Ch)\left(\frac{B-a}{1+ah}\right)^2.
\]
The right side is increasing and tends to \(C-B>0\). Since \(R(0)=b/A<1\) and \(R(a)\to\infty\) at \(B\), there is exactly one threshold \(a_H\in(0,B)\) where \(k-1\) stops beating 1.

To order the thresholds, let \(a_0=k(F-b)/(k-1)\) be the unique equality of \(T_k\) and \(T_1\), and \(g=F-a_0=(C-F)/(k-1)>0\). Declining increments of \(f\) give \(F\ge b+(k-1)\alpha\), hence \(g\le b-\alpha\). Therefore \(B-a_0=g+b-\alpha\ge2g\), while \(P-a_0=k(A-b+g)>kg\), and \(h\le (k-2)/(2kb)\le(k-2)/(2kg)\). Substitution into (8) proves
\[
 T_{k-1}(a_0)<\frac1{kg}+\frac1{2g}+\frac{k-2}{2kg}
   =\frac1g=T_1(a_0)=T_k(a_0).
\]
In particular \(a_L<a_0<a_H\). The unique minimizing choice among \(\{1,k-1,k\}\) is therefore \(k\) below \(a_L\), \(k-1\) on \((a_L,a_H)\), and \(1\) above \(a_H\) as long as \(a<C\), with adjacent ties at positive transitions. If the singleton shock rate is zero, the first interval is empty. At \(k=3\) this exhausts replication degrees. For pure independent shocks, full replication beats the other two throughout the stable region, consistently with prior results. For pure job-wide shocks, write \(A=F=b\); the displayed derivative formula for \(R\) is zero at \(a=0\) and strictly positive thereafter on \(0<a<B\), so \(T_1<T_{k-1}\), and also \(T_1<T_k\) whenever \(d=k\) is stable. Hence pure-common shocks give \(d=1\) throughout among the three choices, fully optimizing when \(k=3\).

## Scope and comparison to prior work

[Gardner et al. (2017)](https://kgardner.people.amherst.edu/papers/gardner_opre17.pdf) and [Bonald–Comte (2017)](https://arxiv.org/abs/1604.06763) already give the ordinary independent exponential replica law via coverage rates. [Anton–Ayesta–Jonckheere–Verloop (2021)](https://doi.org/10.1287/opre.2020.2030), [authors' preprint §5](https://arxiv.org/pdf/1903.04414#page=10), already obtain the identical-exponential-replica stability endpoint \(a<2b\) when \(d=k-1\) by the saturated active-job count. We do not claim these endpoints as new stability results. The new mechanism is the service-time shock reduction with dependent replicas, the OI/matroid criterion, the stationary and response formulas at intermediate correlation, and the above exact optimizer comparisons. The related 2026 skill-based Whittle/P&S account discusses independent service models, not the within-job shock law here. No targeted primary result locating this exact correlated criterion or three-server optimization was found.

A separate consistency check concerns only the verified [Anton et al. preprint, Lemma 20 and Appendix E](https://arxiv.org/pdf/1903.04414#page=37). The identical-replica specialization of (8) gives \(\mathbb EN=a/b+a^2/(k b^2)+O(a^3)\), whereas the preprint's displayed second coefficient at \(d=k-1\) is \(3/(2kb^2)\). In its Appendix E the stated FCFS extra delay for a same-type predecessor of size \(B_1\) integrates to \(B_1^2/2\) over arrival times in \([-B_1,0]\), giving \(1/b^2\) after averaging, not \(3/(2b^2)\). The same correction follows directly without the low-traffic derivative: for any uniform \(d\) with identical exponential copies under FCFS or ROS, put \(M=\binom{k}{d}\) and let \(J\) be the number of jobs in service somewhere. At small \(a<b\), the queue count is dominated by the ordinary rate-\(b\) single-server birth-death chain because each nonempty state has at least one active exponential job. In stationarity, level crossings give \(a=b\mathbb E J\), \(\mathbb P(N=1)=a/b+O(a^2)\), and \(\mathbb E[N;N\ge3]=O(a^3)\). At \(N=2\) only a same-type pair can have just one active job (equal-size different compatibility sets leave a private server for the second). The set of same-type pairs with one active job has inflow \(a\,\mathbb P(N=1)/M+O(a^3)\) and outflow per state \(a+b\), since the remaining possible inflow is from level three with bounded total rate. A ROS same-type pair with two active jobs, if reached from level three, does not contribute to \(N-J\). Thus \(\mathbb E(N-J)=a^2/(M b^2)+O(a^3)\), giving the claimed endpoint comparison. This observation is not a separate claimed closure or a statement about an unverified publisher version.