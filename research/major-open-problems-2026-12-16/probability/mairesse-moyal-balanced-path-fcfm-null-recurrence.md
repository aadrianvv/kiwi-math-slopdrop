# First-Come First-Matched is null recurrent on the balanced four-vertex path

Proposed proof, not externally refereed. In the one-at-a-time model of [Mairesse–Moyal (2014 preprint; 2016), Proposition 2](https://arxiv.org/pdf/1404.6677#page=12), equality in a necessary independent-set inequality rules out positive recurrence but does not decide null recurrence versus transience. [Bušić (2024), §3.7, printed p. 48](https://www.di.ens.fr/~busic/HDR/Memoire_HDR.pdf#page=53) explicitly raises the null-recurrent case. On the balanced path \(\ell_1-b_1-b_2-\ell_2\), with rates \(a\) on each of \(\ell_1,b_1\), \(b\) on each of \(\ell_2,b_2\), \(a,b>0,\ a+b=1/2\), we prove that the actual order-of-arrival **First-Come First-Matched** (FCFM) policy is null recurrent. This gives a contrasting policy to the transient fixed priorities in the [path priority theorem](mairesse-moyal-balanced-path-priority-recurrence.md). It is not a classification on larger graphs or on unbalanced inputs.

The product form is due to [Moyal–Bušić–Mairesse (2021)](https://arxiv.org/abs/1711.02620) in its positive recurrent scope; [Comte (2022)](https://doi.org/10.1080/15326349.2021.1962352) treats the order-independent loss formulation. We give direct unnormalized balance at the present critical input and use it only to bound excursion occupation of rare ordering configurations. No stationary probability or collapse to a count Markov chain is assumed.

## 1. An invariant weight and its rare priority violations

The chain stores the ordered word \(w=i_1\ldots i_n\) of waiting types in arrival order. Its set of letters is independent. An incoming type without a neighbor appends; otherwise it deletes its first compatible waiting item. Every admissible word is accessible from the empty word by its own arrivals, and any word can be emptied by successively sending a neighbor of its first item, so the word chain is irreducible.

Let \(S_j\) be the first \(j\) letters' type set, \(d(S)\) the arrival mass of the neighborhood of \(S\), and \(\lambda_i\) the type probabilities. Define
\[
             \pi(w)=\prod_{j=1}^n\frac{\lambda_{i_j}}{d(S_j)},\qquad
             \pi(\varnothing)=1.
\tag{1}
\]
All denominators for nonempty sets are positive. This unnormalized weight is invariant even at the present boundary. For a nonempty \(w\), its append predecessor contributes \(\pi(w)d(S_n)\). For a deletion predecessor insert an admissible type \(h\notin N(S_n)\) at position \(j\), \(1\le j\le n+1\). The rate at which the inserted type is deleted leaving \(w\) through that position is \(d(S_{j-1}\cup\{h\})-d(S_{j-1})\), since earlier compatible types would get matched first. Set \(r_k=d(S_k)/d(S_k\cup\{h\})\), \(r_0=0\). By (1) the weight of the predecessor times this rate is
\[
 \pi(w)\lambda_h(1-r_{j-1})\prod_{k=j}^n r_k .
\]
Summing over positions telescopes to \(\pi(w)\lambda_h\). Repeated inserted letters do not double count transitions: if the same occurrence type already appears in the prefix, its later position has deletion rate zero, and different true deletion positions have disjoint arrival triggers. Summing over \(h\) gives \(\pi(w)(1-d(S_n))\). The empty target has no append predecessor and the same deletion sum (with \(S_n=\emptyset\)). This proves invariance.

Let \(X,Y\) be the two signed leaf-minus-base counts. In isotropic coordinates \(z=(X/\sqrt a,Y/\sqrt b)\) let \(r=|z|\) and
\[
      \zeta=X/a+Y/b=e\cdot z,\qquad e=(1/\sqrt a,1/\sqrt b).
\]
A cross-base match with \(\zeta>0\) can occur only when the word has positive leaf count \(x\) on one side and positive base count \(k\) on the other, and begins with that base. For example the word lies in \(\{\ell_1,b_2\}^{x+k}\) and begins with \(b_2\). Every prefix then has the same neighborhood \(\{b_1,\ell_2\}\) of mass \(1/2\). Its weight is exactly \((2a)^x(2b)^k\), regardless of the remaining order. On words of length \(m\) beginning with this base, the aggregate weights are therefore \(2b\) times the binomial law of \(x\) with \(m-1\) trials of parameter \(2a\). The same statement with \(a,b\) interchanged holds on the other mixed-support side. Fix any \(1/2<\gamma<1\). Since \(r\) is comparable to \(m=x+k\) on these words and
\(\zeta=(a^{-1}+b^{-1})(x-2am)\), a binomial Chernoff bound gives
\[
 \pi\{w:|w|=m,\ \zeta>r^\gamma,\ w
                    \text{ admits a cross-base update under FCFM}\}
             \ \le C\exp(-c m^{2\gamma-1}) .
\tag{2}
\]
The total invariant weight of such exceptional states is finite. A cross forced when the other leaf is absent has \(\zeta\le0\) and is never exceptional.

## 2. An excursion Lyapunov bound, without reversibility

Without base–base matches, the signed state makes centered steps \(\pm(1/\sqrt a,0)\) of probabilities \(a\) each, and \(\pm(0,1/\sqrt b)\) of probabilities \(b\) each. This is a formal baseline on the whole plane; an actual cross replaces one negative axis step by a positive step on the opposite axis. For \(r\) large put
\[
     g(z)=\log r - C_0\zeta r^{\gamma-2}+c_0,\qquad
     f(z)=\log g(z).
\tag{3}
\]
Choose \(C_0>4/|e|^2\), and extend by positive values on a finite count ball so that \(g\ge1\) and \(f\ge0\); this defines \(f\) on both feasible and formal baseline counts. It is coercive as a function of the word length because a waiting list cannot contain both signs in either leaf–base pair.

The baseline increment is \(\Delta f+O(r^{-4})\), by the symmetric steps in isotropic coordinates. Here \(\Delta g=O(r^{\gamma-3})\), \(|\nabla g|\ge c/r\) for large \(r\), and \(g\sim\log r\); hence
\[
   \Delta f=\Delta g/g-|\nabla g|^2/g^2
                       \le -c/(r^2\log^2 r).
\]
This dominates the fourth-order discrete error. A cross update changes the baseline increment by \(D_e f+O(r^{-2}/\log r)\), by Taylor expansion from \(z\) along the two fixed axis steps. From (3),
\[
 D_e g =\frac{\zeta}{r^2} -
   C_0 r^{\gamma-2}\left(|e|^2-(2-\gamma)\frac{\zeta^2}{r^2}\right).
\]
When \(|\zeta|\le |e|r/2\) and \(\zeta\le r^\gamma\), the parenthesis is at least \(|e|^2/2\); our choice makes this derivative at most \(-r^{\gamma-2}\). When \(\zeta<-|e|r/2\), the leading negative term dominates the \(O(r^{\gamma-2})\) correction. These cover all large states with \(\zeta\le r^\gamma\). Thus \(D_e f\le-c r^{\gamma-2}/\log r\) there, and the cross correction is nonpositive. It follows that positive drift \((Pf-f)_+\) is supported on the exceptional states in (2) and a finite set. It is uniformly bounded, since every update has bounded size and the large-radius first derivatives of \(f\) are bounded. We conclude
\[
                    \sum_w\pi(w)(Pf(w)-f(w))_+<\infty .
\tag{4}
\]

Here is why (4) suffices without an invariant probability. For the chain from zero and first strictly positive return \(\tau_0\), the excursion occupation weight
\[
 \Gamma(w)=\mathbb E_0 \sum_{j=0}^{\tau_0-1}\mathbf1_{\{W_j=w\}}
\]
is at most \(\pi(w)\). For the zero state this is equality. On all other states iterate the invariant equation restricted to those states, keeping the incoming mass \(\pi(0)P(0,\cdot)\) at each iteration and discarding the nonnegative remainder. The sum of the iterates is exactly the excursion occupation away from zero. Stop at the first return, the first length \(\ge R\), or a deterministic truncation time, whichever comes first. The expected stopped \(f\) is bounded by \(f(0)+\sum_w\Gamma(w)(Pf-f)_+(w)\), uniformly in both truncations. Nonnegativity and coercivity therefore imply that the probability to reach length \(R\) before returning to zero tends to zero as \(R\to\infty\). A trajectory avoiding zero cannot remain forever in any finite word-length bounded set, by irreducibility and the finite positive probabilities of paths to zero from that set. Thus the empty word is recurrent.

Finally \(X-Y\) changes by an independent symmetric \(\pm1\) under the external arrivals: a base–base match increments both signed counts relative to their arrival steps, leaving their difference unchanged. This projection has no invariant probability. Hence the full word chain is null recurrent. The proof distinguishes FCFM from the static priorities by the binomial rarity of macroscopically adverse chronological choices under its unnormalized invariant weight, not by an assertion about worst-case arrival-order histories.