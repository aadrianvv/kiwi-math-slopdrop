# Erdős–Turán for all context-free digit sets

**Research manuscript, 17 December 2026.** A class theorem, not the unrestricted conjecture. The context-free growth input is classical; the new step is its two-sided arithmetic use. Proof checked independently; priority remains provisional.

**Theorem.** Fix an integer base \(k\ge2\). Let \(A\subseteq\mathbb N_0\) have context-free **canonical** base-\(k\) digit language \(L\). Exactly one holds:
1. \(|A\cap[0,X]|=O((\log(2+X))^d)\) for some finite \(d\).
2. There are \(c,\eta>0\) and a strictly increasing sequence \(N_n\) with \(r_A(N_n)\ge cN_n^\eta\), even for unordered pairs.

In case 1 no fixed-fold sumset \(hA\) is cofinite. Thus all context-free digit asymptotic bases of order two satisfy Erdős–Turán with power-law spikes. Appending \(h-2\) copies of a fixed member transfers the spikes to the \(h\)-term representation count for every \(h\ge2\).

## 1. Synchronized two-sided returns

Use most-significant-digit-first expansions without leading zeros except the single word 0. If \(L\) is bounded in the language-theoretic sense \(L\subseteq w_1^*\cdots w_d^*\), discard empty \(w_i\). Through length \(l\) there are at most \((1+l)^d\) possible exponent tuples. Since integer size \(X\) allows at most \(O(\log(2+X))\) digits, this proves alternative 1 (including the empty language). Nonnegativity bounds the number of elements of \(hA\) through \(X\) by \(|A\cap[0,X]|^h=o(X)\).

Suppose \(L\) is not bounded. Trim the grammar to variables occurring in some successful terminal derivation. The Ginsburg–Spanier commutative-side criterion (Theorem 5.1, stated and applied as Theorem 4 in Bridson–Gilman, p. 2) supplies a variable \(D\) and returns \(D\Rightarrow^*u_iDv_i\) for \(i=0,1\), with all \(u_i,v_i\) terminal words and with \(u_0u_1\ne u_1u_0\) or \(v_1v_0\ne v_0v_1\). Indeed nonboundedness means that the attainable left or right return words are not pairwise commuting at some useful variable. From a successful tree through \(D\), finish all terminal yields outside that occurrence to get \(S\Rightarrow^*\alpha D\beta\), and choose a terminal completion \(D\Rightarrow^*\gamma\); the fixed words can be empty.

Compose the two returns in opposite orders to get
\[
 (U_0,V_0)=(u_0u_1,v_1v_0),\qquad
 (U_1,V_1)=(u_1u_0,v_0v_1).
\]
Then \(D\Rightarrow^*U_iDV_i\), \(|U_i|=a\) and \(|V_i|=b\) independently of \(i\), and at least one side has distinct blocks. Thus \(d'=a+b\ge2\). This simultaneous synchronization, not merely equal total lengths or matching one side, makes the sum argument possible.

For \(n\ge1\) and \(\varepsilon=(\varepsilon_1,\ldots,\varepsilon_n)\in\{0,1\}^n\), the word
\[
 W_\varepsilon=\alpha U_{\varepsilon_1}\cdots U_{\varepsilon_n}
             \gamma V_{\varepsilon_n}\cdots V_{\varepsilon_1}\beta
\]
is legal. The distinct blocks on one side occupy known disjoint slots, so these are \(2^n\) distinct words. As members of the original canonical language they represent \(2^n\) distinct positive integers \(x_\varepsilon\). The complement \(\bar\varepsilon\) swaps the two fixed blocks in each corresponding slot. Expanding in powers of \(k\), before any carries, shows that all sums \(x_\varepsilon+x_{\bar\varepsilon}=N_n\) are equal. The complement involution has \(2^{n-1}\) distinct unordered pairs. If desired, writing \([w]\) for digit value, \(q=k^{|\beta|}\), \(g=k^{|\gamma|}\) and \(F_j(n)=\sum_{r=0}^{n-1}k^{jr}\), the sum is
\[
 N_n=2[\alpha]qg k^{d'n}
    +([U_0]+[U_1])qg k^{bn}F_a(n)
    +2[\gamma]q k^{bn}
    +([V_0]+[V_1])q F_b(n)+2[\beta].
\]
An empty side has zero coefficient for its corresponding term.

The common word length is \(l_n=l_0+nd'\), \(l_0=|\alpha\gamma\beta|\). Canonicity gives \(2k^{l_n-1}\le N_n<2k^{l_n}\). These bands are disjoint and increasing, so \(N_n\) strictly increases. For \(\eta=\log_k(2)/d'\), the upper band endpoint gives \(2^{n-1}\ge\frac12(2k^{l_0})^{-\eta}N_n^\eta\). This proves alternative 2. It cannot coexist with alternative 1, since \(r_A(N)\le|A\cap[0,N]|\). Appending the fixed copy of \(a_0\in A\) to every pair preserves distinct multisets and shifts the common sums by \((h-2)a_0\), retaining the same exponent after adjusting the constant.

## 2. A context-free 2-basis with no substantial regular subset in its given base

For \(m\ge1\) define
\[
 H_m=\{ak^m:k^{m-1}\le a<k^{m+2}\},\qquad
 L_m=\{k^{2m-1}+b:0\le b<k^m\},\qquad
 A_*=\bigcup_{m\ge1}(H_m\cup L_m).
\]
For \(k^{2m}\le n<k^{2m+2}\) write \(n=qk^m+b\), \(0\le b<k^m\). Then \(n=(q-k^{m-1})k^m+(k^{2m-1}+b)\). Since \(q\ge k^m\) and \(k\ge2\), the first term is in \(H_m\), the second in \(L_m\). This gives every \(n\ge k^2\).

The \(H\) words have a nonzero-leading block of length \(m+j\), \(j\in\{0,1,2\}\), followed by \(m\) zeros. Use \(B\to\epsilon\mid aB0\) for arbitrary digit \(a\), and \(S_H\to c v B0\) with \(c\ne0\) and \(v\) any digit word of one of the three lengths \(j\). The \(L\) words are \(10^{m-1}w\), \(|w|=m\); use \(S_L\to1C,\ C\to a\mid0Ca\). The union is context-free.

An \(H\) word of length \(l\) has a trailing zero run of at least \(l/2-1\), and an \(L\) word has a zero run of at least \(l/2-1\) immediately after its leading 1. No DFA for a canonical regular sublanguage can have a productive loop with a nonzero digit: repeat it to obtain arbitrarily long accepted words \(\alpha u^j\beta\) with both zero runs bounded (the loop has a nonzero digit each time). Thus every accepting path has a bounded number of nonzero digits: repeated states after two distinct nonzero steps would exhibit such a loop. Each regular sublanguage therefore has polynomial word growth, so no \(k\)-automatic subset of \(A_*\) is a finite-order asymptotic basis. This is not just an automatic basis with additional context-free elements.

## 3. Optional strengthening: no automatic asymptotic subbasis in any base

If \(\ell\) and \(k\) are multiplicatively dependent, ordinary block grouping carries \(\ell\)-automatic sets to \(k\)-automatic sets: pass through the common power \(\ell^s=k^t\), padding once at the beginning when grouping, and remove leading padding after expanding. These are finite-state operations. Thus §2 suffices.

For independent bases, suppose \(R\subseteq A_*\) is \(\ell\)-automatic but not of polylogarithmic counting. Its regular, canonical word language is unbounded. Apply the same commutative-side criterion to a trimmed right-linear grammar from its DFA (so the right sides of returns are empty), and compose the noncommuting returns in opposite orders. This gives distinct nonempty equal-length loops \(u,v\) at one state with \(\alpha u^n\beta,\alpha v^n\beta\) all accepted. Set \(\lambda=\ell^{|u|}=\ell^{|v|}\). For a loop \(w\in\{u,v\}\) the values have the form \(x_n=C\lambda^n+D_0\), where \(C>0\) and
\[
 D_0=[\beta]_\ell-\ell^{|\beta|}[w]_\ell/(\lambda-1).
\]
The two possible \(D_0\)'s differ, so choose \(D_0\ne0\). Fix a prime \(p\mid k\). If \(p\mid\lambda\), the finite \(p\)-adic valuation of \(D_0\) is eventually the valuation of \(x_n\). If \(p\nmid\lambda\), write \(x_n=(a\lambda^n+b)/(\lambda-1)\) with integers \(a,b\). Choose \(n_0\) with \(x_{n_0}>0\), set \(s_0=v_p(a\lambda^{n_0}+b)\), and take a positive multiplicative period of \(\lambda\) modulo \(p^{s_0+1}\). This keeps \(v_p(x_n)\) fixed on the infinite arithmetic progression \(n=n_0+jT\). In the first case take \(T=1\) and start sufficiently late.

On this progression all sufficiently large \(x_n\) lie outside \(\bigcup H_m\): membership in \(H_m\) forces \(v_p(x_n)\ge m v_p(k)\) and \(x_n<k^{2m+2}\). Hence they are in \(\bigcup L_m\). But \(x\in L_m\) means \(x=k^{2m-1}+O(k^m)\), so \(\log_k x\) is within \(o(1)\) of an odd integer as \(x\to\infty\). The differences of \(\log_k x_n\) between successive members of the progression therefore approach the even integers. They converge to \(T\log_k\lambda\), which must be an even integer since \(2\mathbb Z\) is closed. This contradicts multiplicative independence. Thus every automatic subset of \(A_*\), in every base, is of polylogarithmic counting. In particular no automatic subclass result already settles this witness.

## 4. Priority boundary

- Ginsburg and Spanier, *Bounded ALGOL-like languages*, Trans. AMS 113 (1964), 333–368, https://doi.org/10.1090/S0002-9947-1964-0181500-1, Theorem 5.1: classical boundedness criterion. Bridson and Gilman, *Context-free languages of sub-exponential growth*, JCSS 64 (2002), https://people.maths.ox.ac.uk/bridson/papers/CFpoly/ and readable primary-text mirror https://citeseerx.ist.psu.edu/document?doi=5e6253976c2ea094799028b33ae4ebc918841388&repid=rep1&type=pdf#page=2, explicitly give the needed useful-variable gate. Their proof matches lengths on the noncommuting side for word growth; it does not give digit alignment on both sides or arithmetic representations.
- Seda Albayrak, *Sparse Automatic Sets* (Waterloo, 2020), Theorem 74, https://uwspace.uwaterloo.ca/items/11948f69-5970-4551-b092-0a52928d3c84, already proves power-law representation spikes for automatic bases. Her proof pairs opposite binary choices of equal-length DFA loops. Bell–Hare–Shallit, https://arxiv.org/abs/1710.08353, characterize automatic additive bases and determine least order; do not attribute the representation theorem to them.
- Targeted searches for context-free digit bases, pushdown and Erdős–Turán did not locate this context-free class theorem. That is provisional scope evidence, not an exhaustive priority proof. This is about power-law spikes in integer size (or polylogarithmic integer counting), not growth of words alone. No conclusion about unrestricted Erdős–Turán or context-sensitive classes.
