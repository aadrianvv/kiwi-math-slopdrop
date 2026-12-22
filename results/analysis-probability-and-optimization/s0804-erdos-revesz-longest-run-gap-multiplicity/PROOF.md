# Record extremes of longest-run gaps and multiplicities: Erdős–Révész 1987 Questions 8–9

[Original 1987 paper, §2.2, printed p.61, items 8–9](https://users.renyi.hu/~p_erdos/1987-26.pdf#page=3) asks for the asymptotic separation of the two longest head runs and the maximal-run multiplicity. We give their simultaneous exact almost-sure upper classes in ordinary toss time, and joint extremal Poisson laws in logarithmic time. The closely adjacent heads-versus-tails difference in their item 7 is **prior** [Móri (1994), II](https://doi.org/10.1007/BF01876373); neither it nor the different interval-persistence question is claimed here.

Take independent tosses with probability \(p\in(0,1)\) of heads and write \(q=1-p\). The argument more generally permits a two-state homogeneous Markov chain whose head continuation probability is \(p\), and whose tail continuation probability is any \(p_{\rm tail}\in(0,1)\). A head run is a maximal contiguous block of heads in the observed word; a run in progress counts to its observed length. Put \(D_n=H_n^{(1)}-H_n^{(2)}\), where the two largest head-run lengths are counted with multiplicity (use length zero when lacking a run), and let \(M_n\) count the runs attaining the head maximum (zero if there is no head).

**Exact upper classes.** For any nondecreasing real \(f:\mathbb N\to[1,\infty)\), each of the probabilities below is either zero or one, with the indicated exact criterion:
\[
 \begin{split}
 \mathbb P(D_n\ge f(n)\ {\rm i.o.})=1
   &\quad\Longleftrightarrow\quad\sum_{n\ge2}\frac{p^{f(n)}}n=\infty,\\
 \mathbb P(M_n\ge f(n)\ {\rm i.o.})=1
   &\quad\Longleftrightarrow\quad\sum_{n\ge2}\frac{q^{f(n)}}n=\infty .
 \end{split}                                                       \tag{1}
\]
In particular, almost surely,
\[
 \begin{split}
 \limsup_n D_n/\log\log n
 &=\lim_n\max_{j\le n}D_j/\log\log n=1/\log(1/p),\\
 \limsup_n M_n/\log\log n
 &=\lim_n\max_{j\le n}M_j/\log\log n=1/\log(1/q).
 \end{split}                                                       \tag{2}
\]
Here and below ordinary logs are natural. For \(a=p\) or \(q\), at the threshold \((\log\log n+\theta\log\log\log n)/\log(1/a)\), infinitely many crossings occur exactly for \(\theta\le1\). The full series (1) also decides smaller iterated corrections.

**Joint extreme laws.** Set \(c=q/\log(1/p)\), \(L_N=c\log N\). Use integer thresholds \(d_N,m_N\) along any subsequence with \(L_N p^{d_N-1}\to\lambda_D\in(0,\infty)\) and \(L_N q^{m_N-2}\to\lambda_M\in(0,\infty)\). The point process of strict head-record peaks with gap at least \(d_N\), marked by the excess and located at their log time divided by \(\log N\), tends to a Poisson point process on \([0,1]\times\mathbb Z_{\ge0}\) with intensity
\[
 dt\,\lambda_D\, q p^k\quad (k=0,1,\dots).
\]
The process of maximum-tie peaks of the completed head-record plateaux, with threshold \(m_N\) and excess marks, tends to an **independent** Poisson point process with intensity \(dt\,\lambda_M\,p q^k\). The plateau peak in chronological tosses is at the toss when the next, longer record run is seen to the old record length (before it exceeds that length). Thus for the running maxima through \(N\),
\[
 \mathbb P\bigl(\max_{n\le N} D_n<d_N,\ \max_{n\le N}M_n<m_N\bigr)
 \longrightarrow e^{-\lambda_D-\lambda_M}.                         \tag{3}
\]
There are corresponding joint extremal-process laws at the time horizons \(\lfloor N^s\rfloor\), \(0<s\le1\), by restricting the two independent marked Poisson limits to \([0,s]\). Repeating for tail runs in the Markov-chain version gives four independent limiting point processes at their respective lattice phases, two for each sign. The result is about chronological running extremes and their rare peak locations, not the marginal law of \(M_n\) at a typical deterministic \(n\).

## 1. Independent record-height increases and record-level tie counts

The completed head-run lengths \(X_i\) are i.i.d. with \(\mathbb P(X_i\ge k)=p^{k-1}\) for \(k\ge1\). In the Markov-chain version this follows by restarting at successive switches; completed tail lengths are independent of them and i.i.d. with the corresponding geometric law. A finite initial delay to the first head does not matter. All stopping indices in this part are in the filtration revealing complete head-run lengths, not stopping times for individual observed tosses.

Let \(I_1=1,I_{r+1}=\inf\{i>I_r:X_i>X_{I_r}\}\) be the strict record indices and \(K_r=X_{I_r}\) the heights, with \(K_0=0\). Set \(\Delta_r=K_r-K_{r-1}\). For each \(r\), let
\[
 \Gamma_r=1+\#\{I_r<i<I_{r+1}:X_i=K_r\}
\]
be the completed-run multiplicity at the end of the record plateau. At height \(k\), discard all draws less than \(k\). The remaining draws equal \(k\) with probability \(q\) and exceed it with probability \(p\), independently. Upon the first exceedance, its overshoot over \(k\) is independent of the equality count and has the positive geometric law with tail \(p^{j-1}\). Thus conditional on the past up to \(I_r\), \((\Gamma_r,\Delta_{r+1})\) has product law independent of the record level and past. Also \(\Delta_1=X_1\) has the same overshoot law. Induction at the successive \(I_r\) proves that all the variables \((\Delta_r)_{r\ge1},(\Gamma_r)_{r\ge1}\) form two mutually independent i.i.d. sequences, with
\[
 \mathbb P(\Delta_r\ge j)=p^{j-1},\qquad \mathbb P(\Gamma_r\ge j)=q^{j-1}\quad(j\ge1). \tag{4}
\]
This assertion does not make the record times independent of the marks.

## 2. Transfer to fixed toss time, including transient ties within a record run

Let \(B_r\) be the last toss of the head run at index \(I_r\), and \(P_r=B_{r+1}-\Delta_{r+1}\), the toss at which the next strict record run attains precisely the old length \(K_r\). At \(B_r\), \(D_{B_r}=\Delta_r\), since the second-longest length is \(K_{r-1}\). At any time after the \(r\)-th record first beats the old level and before the next record first beats \(K_r\), the current maximum is some number between \(K_{r-1}+1\) and \(K_r\) and the second maximum is at least \(K_{r-1}\). Thus its gap cannot exceed \(\Delta_r\); even during a new record run before its end the increasing gap cannot exceed the eventual record overshoot. At \(P_r\), the \(r\)-th complete record plateau's \(\Gamma_r\) occurrences of \(K_r\) are all already present, and the partial new run contributes one additional tie. That is the largest multiplicity ever reached at the integer level \(K_r\). If a strict record run passes through an intermediate uncompleted-record height, its multiplicity at that height is one. In particular with \(R(n)=\#\{r:B_r\le n\}\), for all large \(n\) (when the sets are nonempty),
\[
 \begin{split}
 \max_{r\le R(n)}\Delta_r
 &\le \max_{j\le n}D_j\le\max_{r\le R(n)+1}\Delta_r,\\
 \max_{r<R(n)}(\Gamma_r+1)
 &\le \max_{j\le n}M_j\le\max_{r\le R(n)}(\Gamma_r+1).
 \end{split}                                                       \tag{5}
\]
Counting only completed runs gives \(\Gamma_r\), not \(\Gamma_r+1\), and in particular changes the phase in (3).

The number of head runs through \(n\), divided by \(n\), tends to a positive constant: this is the strong law for completed alternating head-tail pairs of finite mean, with the single in-progress pair negligible. The maximum of the first \(m\) positive geometric variables is asymptotic to \(\log m/\log(1/p)\) almost surely. For example, on dyadic blocks this follows from a union bound above \((1+\epsilon)\log m/\log(1/p)\), the independent product bound below \((1-\epsilon)\log m/\log(1/p)\), and monotonic interpolation; the partial run of the original path is sandwiched between the maxima with and without its completion. Hence \(H_n^{(1)}\sim\log n/\log(1/p)\). The strong law \(K_r/r\to1/q\) from (4) and \(H^{(1)}_{B_r}=K_r\) now yield
\[
 \frac{\log B_r}{r}\longrightarrow 1/c,\qquad
 \frac{\log P_r}{r}\longrightarrow 1/c,\qquad R(n)\sim c\log n.      \tag{6}
\]
For \(P_r\) use \(B_r<P_r<B_{r+1}\); even when the overshoot is one this comparison is strict.

Fix any deterministic \(0<\alpha<1/c<\beta\). Each sufficiently late \(B_r,P_r\) is bounded between \(e^{\alpha r}\) and \(e^{\beta r}\). The same lower bound holds for \(B_{r-1}\) for sufficiently large \(r\) (since \(\log B_{r-1}/r\to1/c\)). In the divergent case of (1), the independent trials \(\Delta_r\ge f(\lceil e^{\beta r}\rceil)\), or \(\Gamma_r+1\ge f(\lceil e^{\beta r}\rceil)\), succeed infinitely often by (4) and Borel–Cantelli, and witness genuine chronological crossings at \(B_r\), respectively \(P_r\). In the convergent case any crossing at a large time belongs to a record whose gap is bounded by \(\Delta_r\), or a plateau whose multiplicity is bounded by \(\Gamma_r+1\); that time is at least \(B_{r-1}\) in either case. The probabilities at boundary \(f(\lfloor e^{\alpha r}\rfloor)\) are summable by (4); the possible in-between heights have \(M_n=1\) and cannot matter when the series converges. For any positive exponential grouping rate the comparison
\[
 \sum_n a^{f(n)}/n=\infty\quad\Longleftrightarrow\quad
 \sum_r a^{f(\lfloor e^{b r}\rfloor)}=\infty\qquad(0<a<1,\ b>0)
\]
follows by bounding between successive group endpoints using monotonicity. Integer thresholds change each tail probability by bounded positive factors. This proves (1).

The limsups in (2) follow by \(f(n)=a_0\log\log n\) in (1). For the limits of chronological running maxima, the i.i.d. sequence of geometrically tailed marks has running maximum asymptotic to \(\log r/\log(1/p)\), or \(\log r/\log(1/q)\), by the same dyadic bounds as for the original geometric sequence. Then (5)–(6) give the asserted limits.

## 3. Joint Poisson limits, independence, and lattice phase

Initially replace each logarithmic location by \(r/L_N\), keeping only \(r\le\lfloor L_N\rfloor\). For each array the independent mark at \(r\) exceeds the threshold with probability \(p^{d_N-1}\) or \(q^{m_N-2}\), respectively; conditional excess mass at integer \(k\ge0\) is exactly \(q p^k\) or \(p q^k\), respectively. The Laplace functional is a product over the deterministic indices, whose logarithm converges by a Riemann sum (the sum of squared exceptional probabilities tends to zero) to the indicated Poisson functional. The two products factor exactly by (4); the two marked grids are independent even though their actual chronological clocks are not. Tail masses in \(k\) are uniformly summable by the geometric law.

On every fixed bounded range \(r\le A L_N\), (6) gives
\[
 \sup_{r\le A L_N}\left|\frac{\log B_r}{\log N}-\frac r{L_N}\right|
 +\sup_{r\le A L_N}\left|\frac{\log P_r}{\log N}-\frac r{L_N}\right|\longrightarrow0
 \quad\text{a.s.}
\]
This follows by bounding the error by \(\epsilon r/\log N\) after a random finite index and treating the finitely many smaller indices separately. Changing the cutoff from \(\lfloor L_N\rfloor\) to the actual chronological peak cutoffs only affects, with probability tending to one, indices in \([(1-\epsilon)L_N,(1+\epsilon)L_N]\). The expected number of large marks in this deterministic band is \(O(\epsilon)\), without any independence between index cutoff and its own marks. Let \(\epsilon\downarrow0\). The time change and the tight number of marks therefore preserve the joint convergence. By (5) the same boundary-band argument covers a possible still-active record or plateau at time \(N\), so the probability of no marked peak yields (3). For any finite collection of \(s\in(0,1]\) the identical proof works at the respective log-time cutoffs \(s\); the limiting Poisson time coordinates have no atoms at these boundaries. The use of common log time also gives a joint result with the analogous two independent tail-run arrays, because the two completed-sign length sequences themselves are independent, and all four clock errors go to zero simultaneously.

## 4. Priority and scope

[Móri, Periodica Math. Hungar. 41 (2000), 195–212, Theorems 4.1–4.2 and §5.1](https://mori.web.elte.hu/cikkek/csakileg.pdf#page=13) proves oscillatory ordinary marginal distributions and an exact logarithmic almost-sure empirical distribution of longest-run multiplicity, including biased coins and general patterns. Its §6 derives multivariate marginal asymptotics for distinct-order gaps and their multiplicities. Its introduction also announces some limsup information; we do not claim novelty just for a bare order of growth. The new claims here are the exact chronological rare upper classes (1) via a joint record decomposition, the running-extreme conclusions, and the independent marked Poisson laws with the partial-next-record extra tie retained. No claim is made for the multiplicity of interrupted runs or for a new typical-time marginal distribution. [Móri’s later heads-versus-tails persistence question](https://www.mathnet.ru/php/getFT.phtml?jrnid=tvp&paperid=513&what=fullt#page=24) is also separate from (1)–(3).