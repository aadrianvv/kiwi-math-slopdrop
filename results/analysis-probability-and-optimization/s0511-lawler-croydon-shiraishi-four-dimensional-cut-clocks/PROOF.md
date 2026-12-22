# Exact almost-sure cluster sets of four-dimensional cut-time clocks

Research draft, 19 December 2026. **Prior and scope:** [Lawler, *Cut Times for Simple Random Walk*, EJP 1996, p. 3](https://emis.de/ft/42354#page=3) explicitly proves that the normalized infinite-future cut count does not converge almost surely, by the same mechanism of a return across two fixed-factor time blocks, invoking [*Intersections of Random Walks* (1991), Theorem 4.3.5](https://doi.org/10.1007/978-1-4757-2137-9). [Croydon–Shiraishi, Theorem 1.2(d), §2.3](https://arxiv.org/pdf/2104.03459#page=10) prove the in-probability limit that Lawler indicated. The contribution here is the **exact cluster sets** for both count conventions and the inverse clock, with a summable one-sided estimate; we give a short second-moment proof of the old blocking mechanism and spell out the arbitrary fixed-factor version (also a direct consequence of Lawler's 1991 Theorem 4.3.6(i) by taking the difference of two late-intersection probabilities). The different fixed-window upper bound for no cut times is Lawler's Lemma 7.7.4, as restated in the [four-dimensional UST paper, Lemma 2.15](https://link.springer.com/article/10.1007/s00220-024-05067-7).

**Theorem.** Let \(S\) be simple random walk on \(\mathbb Z^4\), and let \(C_n\) count the integers \(0\le k\le n\) with \(S[0,k]\cap S[k+1,\infty)=\varnothing\). Let \(C_n^{\rm fin}\) instead count the integers \(0\le k\le n\) with \(S[0,k]\cap S[k+1,n]=\varnothing\) (including \(k=n\)). Write \(a_n=n/\sqrt{\log n}\), and let \(\alpha>0\) be the constant in Croydon–Shiraishi's in-probability limit \(C_n/a_n\to\alpha\). For both \(C_n\) and \(C_n^{\rm fin}\), the normalized sequence has almost-sure cluster set exactly \([0,\alpha]\). The infinite-future cut times \(T_1<T_2<\cdots\) have almost-sure cluster set \([\alpha^{-1},\infty]\) after normalizing \(T_j\) by \(j\sqrt{\log j}\); \(\infty\) denotes an actual divergent subsequence. In particular neither cut clock has the corresponding strong law.

Moreover, almost surely, simultaneously for every fixed \(K>1\), there are infinitely many intervals \([n,\lfloor Kn\rfloor]\) containing no infinite-future cut time. Each such interval has a witnessed single return \(S_i=S_j\), \(i\le n<\lfloor Kn\rfloor<j\), which also excludes every cut time in the interval when tested only through the finite horizon \(j\). The theorem does not assert an all-time lower bound for cut counts or an asymptotic for the longest gap variable.

## 1. The localized upper estimate is summable

Put \(b_n=\lfloor n(\log n)^{-9}\rfloor\) and, for \(k\ge b_n\), write
\[
 J_{k,n}=\mathbf1\{S[k-b_n,k]\cap S[k+1,k+b_n]=\varnothing\}.
\]
This is a translation-invariant function of just the \(2b_n\) increments with indices \(k-b_n+1,\ldots,k+b_n\). In particular its mean \(q_n\) does not depend on \(k\). The estimate just before (17) on [Croydon–Shiraishi, PDF p. 11](https://arxiv.org/pdf/2104.03459#page=11), citing Lawler, *Intersections of Random Walks* (1991), Lemma 7.7.3, gives
\[
 q_n=\Pr(J_{n,n}=1)
   =\Pr(n\text{ is an infinite-future cut time})
       \left[1+O\left(\frac{\log\log n}{\log n}\right)\right]
   \sim\frac{\alpha}{\sqrt{\log n}},
\]
where the final asymptotic is their equation (14), credited there to Lawler's 1992 escape theorem. For conventions, reverse the left path with starting point \(S_{n+1}\) and use only its times \(1,\ldots,n+1\), while the forward infinite path includes time zero. These are independent increment sequences, which gives the same one-sided event in their display leading to (14).

For fixed \(n\), partition \(k=b_n,\ldots,n\) into the \(2b_n\) residue classes modulo \(2b_n\). Within each class the \(J_{k,n}\) are independent and each nonempty class has size \(m\ge c(\log n)^9\) for all large \(n\). For every fixed \(\varepsilon>0\), Hoeffding bounds the probability that a class's average exceeds \(q_n+\varepsilon/\sqrt{\log n}\) by \(\exp[-c\varepsilon^2(\log n)^8]\). The union bound over the at most \(2b_n\) classes is summable in \(n\), with no time mesh. Therefore, almost surely for each rational \(\varepsilon>0\), eventually
\[
  \sum_{k=b_n}^n J_{k,n}
  \le (n-b_n+1)\left(q_n+\frac{\varepsilon}{\sqrt{\log n}}\right).
\]
Every infinite-future cut at \(k\ge b_n\) is a local cut counted here. Every finite-horizon cut at \(b_n\le k\le n-b_n\) is also counted here, because its entire test window lies before \(n\); the two endpoint pieces contain at most \(2b_n+2=o(a_n)\) times. Thus the almost-sure limsup of either normalized count is at most \(\alpha\). By the old in-probability statement, a deterministic subsequence for \(C_n/a_n\) tends to \(\alpha\) almost surely; this follows by selecting a subsequence with deviation bounds summable. The same lower limsup holds for \(C_n^{\rm fin}/a_n\) since \(C_n^{\rm fin}\ge C_n\).

## 2. A single block return deletes arbitrarily long relative intervals

Let \(p_t(x)=\Pr(S_t=x)\). The elementary four-dimensional simple-walk local central limit theorem gives \(\sup_x p_t(x)\le C(1+t)^{-2}\) and \(p_t(0)\ge c t^{-2}\) on positive even \(t\). See, for instance, [Lawler–Limic, *Random Walk: A Modern Introduction*, §§2.1, 2.5](https://www.math.uchicago.edu/~lawler/srwbook.pdf); the origin bound also follows directly by integrating \(\widehat p^{\,2m}\) on a ball of radius \(m^{-1/2}\).

Fix integer \(K\ge2\). At scale \(L\) count all pairs of equal vertices with time indices in the two intervals
\[
 I=[L,2L]\cap\mathbb Z,\qquad J=[2KL+1,(2K+1)L+1]\cap\mathbb Z,\qquad
 Z_L=\sum_{i\in I}\sum_{j\in J}\mathbf1\{S_i=S_j\}.
\]
For \(L\ge2\) a fixed positive fraction of the \(O(L^2)\) pairs have even difference, so \(E Z_L\ge c_K>0\). To bound its second moment, order the two earlier indices \(i\le i'\), and let \(a=i'-i\), \(c=|j-j'|\), \(b=\min(j,j')-i'\). Here \(b\ge c_K'L\). If the two return relations are aligned, their constraints on the independent displacement vectors \(A,B,C\) of those consecutive lengths are \(A+B=0,\ B+C=0\). Their probability is at most \(\|p_b\|_\infty\Pr(A=C)\). If the relations are nested, the constraints are \(B=0,\ A+B+C=0\), with probability \(p_b(0)\Pr(A+C=0)\). Symmetry and convolution give in either case the same upper bound
\[
  C_K L^{-2}\,p_{a+c}(0)\le C_K' L^{-2}(1+a+c)^{-2}.
\]
This includes \(a=0\), \(c=0\), and the duplicate pair. There are \(O(L^2)\) choices of the two leftmost times in their respective intervals for each \(a,c\). Summing \(0\le a,c\le L\) gives \(E Z_L^2\le C_K\log(2+L)\), since the number of ordered pairs with \(a+c=u\) is at most \(u+1\). Cauchy–Schwarz yields \(\Pr(Z_L>0)\ge c_K/\log(2+L)\).

Now take the integer scales \(L_m=(2K+3)^m\). The event \(Z_{L_m}>0\) uses only increments with indices in \([L_m+1,(2K+1)L_m+1]\), because the common offset \(S_{L_m}\) cancels. These sets of increments are disjoint, and the sum of the event probabilities diverges. The second Borel–Cantelli lemma gives infinitely many successful scales. If \(S_i=S_j\) witnesses a success, every \(k\in[i,j-1]\) fails both the infinite-future test and the finite-future test through any horizon \(\ge j\). In particular \([2L_m,2KL_m]\) is cut-free, and with \(j\) the actual return time,
\[
 C_j\le C_{2L_m}+1,\qquad
 C_j^{\rm fin}\le C_{2L_m}^{\rm fin}+1.
\]
The finite inequality follows because \(k\le2L_m\) cut through \(j\) entails \(k\) cut through \(2L_m\); all intermediate times up to \(j-1\) fail, and \(j\) contributes one. Since \(j>2K L_m\) and \(j\le(2K+1)L_m+1\), section 1 bounds the liminf of both normalized sequences by \(\alpha/K\). The intersection of these probability-one events over all integer \(K\ge2\) gives zero liminf and the claimed simultaneous statement for real \(K>1\) by containment.

## 3. Complete cluster sets and the inverse clock

Both counts can increase by at most one in a single time step: for the finite count no old time can acquire cut status when its testing horizon is lengthened. Since \(a_n\) eventually increases, positive jumps of each normalized count are bounded by \(1/a_{n+1}\to0\). Given zero liminf and limsup \(\alpha\), first upward crossings of any fixed level in between yield subsequences at that level. By boundedness and the endpoints already proved, both cluster sets are exactly \([0,\alpha]\).

The infinite-future count is constant from \(T_j\) through \(T_{j+1}-1\). Thus the limsup over all \(n\) equals the limsup over \(n=T_j\), and its liminf also equals the liminf over \(n=T_j\), because the normalized values at \(T_{j+1}-1\) and \(T_{j+1}\) differ by \(o(1)\). More generally positive increases of \(j/a_{T_j}\) are at most \(1/a_{T_{j+1}}\) between two consecutive cut times, so the cluster set of \(j/a_{T_j}\) is \([0,\alpha]\). There are infinitely many cut times by the positive limsup in section 1. For \(j\) large write
\[
 \frac{T_j}{j\sqrt{\log j}}
 = \left(\frac{j}{a_{T_j}}\right)^{-1}
   \sqrt{\frac{\log T_j}{\log j}}.
\]
Here \(T_j\ge j-1\) and \(\log T_j/\log j\to1\) on any subsequence with \(j/a_{T_j}\) tending to a positive constant, by \(\log j=\log T_j-\tfrac12\log\log T_j+O(1)\). This yields every finite cluster value at least \(\alpha^{-1}\), none below, and a subsequence diverging to \(+\infty\) from \(j/a_{T_j}\to0\).
