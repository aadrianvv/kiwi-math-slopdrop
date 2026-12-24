# Two simple-spectrum Morse systems with no natural spectral isomorphism

**Theorem.** There are strictly ergodic generalized Morse systems over the same \(3\)-adic odometer and the same fibre group \(G=(\mathbb Z/2)^3\) which have simple spectrum and are spectrally isomorphic, but admit **no** natural (regular) spectral isomorphism. In fact the permutation of the eight character subspaces induced by any spectral isomorphism is uniquely determined and is nonlinear. In particular the systems are not measure-theoretically isomorphic.

This gives a negative answer to Jan Kwiatkowski's [*Natural spectral isomorphisms*, Katsiveli open-problems collection, item 7](https://imath.kyiv.ua/~skolyada/JK1.pdf), in the strong existence sense of Downarowicz–Kwiatkowski–Lacroix: spectral equivalence does not guarantee that *some* isomorphism can be chosen to respect the character-group operation. We do not merely mix interchangeable character spaces of one repeated spectral type. The underlying criterion is from T. Downarowicz, J. Kwiatkowski and Y. Lacroix, [*Spectral isomorphisms of Morse flows*, Fund. Math. 163 (2000), 193–213](https://doi.org/10.4064/fm-163-3-193-213), especially Facts 1, 2, 6, Theorem 4, and [Corollary 3, printed p. 203](https://bibliotekanauki.pl/articles/1205110.pdf#page=11); see also [the authors' precursor, PDF pp. 3–6](https://lacroix.univ-tln.fr/Publis_files/D-K-L98.pdf#page=3) (different Fact numbering). Their introduction explicitly distinguishes the existence question from the choice of an individual intertwiner. Their positive bounded-length results for prime cyclic groups, strongly asymmetric blocks and rank one do not cover this pair. Focused searches did not find an earlier example resolving the existence question; this is not a certification of priority.

## 1. Blocks and the tail condition

Write \(G=B\oplus\mathbb F_2e\), with \(B=\mathbb F_2^2\); let \(b_1,b_2\) be a basis of \(B\) and \(b_3=b_1+b_2\). Define triples
\[
 W_0=W'_0=(0,0,0),\qquad
 W_i=(0,e,b_i),\qquad W'_i=(0,e+d_i,b_i)\quad(i=1,2,3),
 \qquad (d_1,d_2,d_3)=(0,0,b_1).
\]
Use the same infinite periodic list of types on both sides,
\[
             (0,1,0,2,0,1,0,2,3,3)^\infty .                         \tag{1}
\]
A coordinate of the resulting one-sided sequence, starting at index zero, is the sum of the corresponding triple entries selected by the successive ternary digits of the index, from least significant up. This is the usual generalized Morse block product, since every triple begins with zero. The same description holds in a tail obtained by dropping any number of defining triples.

We check the uniform first-lag condition of DKL Fact 1. In a chosen tail, if the lowest \(\ell\) ternary digits of an index are \(2\) and its next digit is \(0\), then adding one changes the group value by the sum of the terminal entries of those \(\ell\) triples plus the middle entry of the next one (minus equals plus). This index pattern has density \(3^{-\ell-1}\). The terminal-entry sum over a full period of (1) is zero. At the four type-zero triples of a whole period, the preceding terminal-entry sums, measured from the beginning of that period, are respectively
\[
                    0,\ b_1,\ b_1+b_2,\ b_2 .
\]
They are the same at each immediately following nonzero triple, all four of which have unchanged middle symbol \(e\) on both sides. Thus by taking the next full period after the start of any tail, the carry formula realizes all of \(B\) at its four zero triples and all of \(e+B\) at the four following triples. The terminals preceding that full period introduce only a fixed translation by an element of \(B\). The relevant indices \(\ell\) are less than \(20\), so the frequency of every first-lag group difference in every tail is at least \(3^{-20}\). The frequencies exist before making this inference: truncating the carry to the first \(m\) digits gives a statistic determined by finitely many places, with density error at most \(3^{-m}\) from the all-\(2\) initial pattern. This proves Fact 1 with a strict smaller constant, giving strict ergodicity and the spectral decomposition into simple character sectors.

For completeness the underlying sequences are aperiodic. At arbitrarily high zero-type positions \(j\), the initial block of length \(3^j\) repeats starting at index \(3^j\); hence an eventually periodic sequence would already be periodic from its start. If it has period \(P\), the tail after dropping \(q\) triples, obtained by sampling at indices \(3^q n\), has period \(m=P/\gcd(P,3^q)\), coprime to \(3\) once \(q\) is large. In that tail choose a zero-type position \(j\) with \(3^j\ge m\). The repetition on the first \(3^j\) entries then implies that \(3^j\) is also a period throughout the tail (check all residues modulo \(m\)). The coprime periods force a constant tail, in contradiction to the first-lag calculation. Both systems have the same \(3\)-adic odometer base from the identical triple lengths. Equivalently one may group one period of triples into a single defining block, exhibiting each sequence as the fixed sequence of a constant-length bijective substitution.

## 2. The unique, nonlinear permutation

Identify a character with \((\lambda,\mu)\in B^*\oplus\mathbb F_2\) by \(\chi_{\lambda,\mu}(b+te)=(-1)^{\lambda(b)+\mu t}\). A projected triple of type \(i\) has signs \((1,(-1)^u,(-1)^v)\), where \(v=\lambda(b_i)\) and \(u=\mu\) for \(W_i\), or \(u=\mu+\lambda(d_i)\) for \(W'_i\). Its normalized autocorrelations at lags one and two are
\[
                   \frac{(-1)^u(1+(-1)^v)}{3},\qquad
                   \frac{(-1)^v}{3}.                              \tag{2}
\]
Thus lag two detects \(v\), and lag one detects \(u\) exactly when \(v=0\).

Define \(\delta(0)=0\). For \(\lambda\ne0\), exactly one nonzero \(b_i\) is killed by \(\lambda\); set \(\delta(\lambda)=\lambda(d_i)\) for that \(i\). The permutation
\[
                    \pi(\lambda,\mu)=(\lambda,\mu+\delta(\lambda))
\]
fixes the trivial character and matches (2) at every block in (1), since it matches the middle bit whenever it is visible. This also holds at all type-zero blocks. Inversion of a character is trivial over this group. DKL's bounded common-length criterion therefore gives spectral isomorphism.

Conversely any matched pair of characters must match lag-two data for types \(1,2\), which are present infinitely often in the tails, so their \(\lambda\)'s must agree. If \(\lambda=0\), lag one immediately forces the two middle bits to agree. Otherwise the unique type with zero \(v\) forces their \(\mu\)'s to differ by \(\delta(\lambda)\). These arguments also show that within either system different characters have different eventual autocorrelation data. DKL's spectral equivalence and orthogonality dichotomy therefore makes the eight distinct character sectors mutually singular within each system, with the trivial sector discrete and all others continuous. Each sector is simple, so the whole spectrum is simple and every spectral isomorphism induces exactly \(\pi\).

But \(\delta\) is not linear: it vanishes on both basis covectors of \(B^*\) and equals one on their sum, which is the covector annihilating \(b_3\). Thus \(\pi\) is not a group automorphism. Equivalently an automorphism on \(G\) would fix the three terminal labels and require a common vector in the three affine lines \(d_i+\langle b_i\rangle\); these are the three sides of a triangle over \(\mathbb F_2\), with no common point.

Finally a measure-theoretic conjugacy would induce a multiplicative spectral isomorphism. In the symbolic model the functions \(x\mapsto\chi(x_0)\) are bounded, unimodular, belong to the \(\chi\)-sector, and multiply according to the group law of the characters. Their images under any multiplicative isomorphism remain unimodular and lie in the uniquely matched sectors. The product law for sectors then forces \(\pi(\chi\chi')=\pi(\chi)\pi(\chi')\), since the product is nonzero and distinct sectors are orthogonal. This contradicts the explicit nonlinearity, proving metric nonisomorphism as well.
