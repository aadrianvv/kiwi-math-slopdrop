# Four forbidden binary words refute the Atminas–Lozin–Moshkov period conjecture

*Research draft. Independently checked; no external peer review.*

Let \(\operatorname{Free}(D)\) be the finite binary words avoiding a finite antidictionary \(D\) under literal contiguous factors. The period of a periodic infinite antichain \(\{a u^m b:m\ge1\}\) is \(|u|\), with \(u\ne\varepsilon\), as in the original problem.

**Result.** For every \(t\ge1\), there is an antidictionary of exactly \(2t+2\) binary words such that the least periodic-antichain period in \(\operatorname{Free}(D)\) is
\[
 P_t=\frac{(1+\sqrt2)^{t+2}-(1-\sqrt2)^{t+2}}{2\sqrt2}
     =5,12,29,70,\ldots.
\]
The witnessing antichain is minimal in the original sense. There is also an antidictionary of \(2t+3\) words with the same least period. The period grows exponentially in the number of forbidden factors, and is of the same order as their total length. In particular four words already disprove the conjectured bound of \(|D|\).

**Source.** This is [Atminas's February 2015 dissertation, Conjecture 2.5.1, p. 20](https://wrap.warwick.ac.uk/id/eprint/67023/1/WRAP_THESIS_Atminas_2015.pdf#page=31), and [Atminas–Lozin–Moshkov, 2017, §6, Conjecture 1](https://wrap.warwick.ac.uk/id/eprint/91011/7/WRAP-WQO-decidable-factorial-languages-Lozin-2017.pdf#page=15). They verify the conjecture for at most three forbidden words, so four is least possible. Their [LATA 2013 extended abstract](https://doi.org/10.1007/978-3-642-37064-9_8) concerns the earlier algorithm; the exact public conjecture is verified here from the 2015 thesis. The 2017 Theorem 3 bounds the period by the sum of the forbidden lengths plus one, and that bound is not contradicted. Targeted searches found no prior disproof of the cardinality conjecture.

## 1. The coding and the antidictionaries

Write \(h(0)=10,\ h(1)=100\) for the concatenation morphism and put \(g(w)=h(w)1\). The extra terminal \(1\) ensures that \(g(w)\) specifies a sequence of **complete** zero gaps of lengths one or two between successive \(1\)'s. In particular
\[
 g(v)\text{ is a factor of }g(w)\quad\Longleftrightarrow\quad
 v\text{ is a factor of }w.                                            \tag{1}
\]
Indeed an occurrence of \(g(v)\) starts and ends at markers \(1\), and its literal zeros determine each complete gap. This same observation applies in a two-sided concatenation of the \(h\) blocks.

Define
\[
 R_0=\{00,11\},\qquad R_t=\{000,11\}\cup g(R_{t-1})\quad(t\ge1),\qquad
 D_t=\{1000,110\}\cup g(R_{t-1}).
\]
Here \(g\) acts elementwise. Every \(g(w)\) has no \(000\) or \(11\), hence no \(1000\) or \(110\); and the words \(g(w)\) here have length at least five. Together with (1), this proves inductively that the displayed sets have incomparable elements and exactly \(|R_t|=|D_t|=2t+2\), so they are genuine minimal antidictionaries.

## 2. The unique nonconstant periodic background

A binary two-sided word avoiding \(000\) and \(11\) has all \(1\)'s isolated and each zero gap of length one or two. Reading those gap lengths minus one decodes a two-sided binary word. By (1), avoiding \(R_t\) is equivalent to having this form with decoded word avoiding \(R_{t-1}\). The \(R_0\)-avoiding words are the two phases of the alternating orbit. It follows that the unique \(R_t\)-avoiding orbit up to shift is the periodic repetition of \(h^t(01)\).

Now a **nonconstant periodic** word avoiding \(1000\) and \(110\) also has exactly the same gap format: any gap of at least three zeros gives \(1000\), and any run of at least two \(1\)'s has a last pair followed by \(0\), giving \(110\). Consequently the only nonconstant periodic orbit avoiding \(D_t\) is the same \(h^t(01)\)-orbit. The remaining periodic orbits are constant \(0\) and constant \(1\).

If an old primitive period has \(a\) zeros and \(b\) ones, its coded period has \(a+2b\) zeros and \(a+b\) ones, and is still primitive: any positional period of the coded word must take markers to markers and so induce a shift by a period of the complete gap sequence. Thus the least positive period is the length obtained by traversing exactly one least-period gap cycle. The count matrix \(\left(\begin{smallmatrix}1&2\\1&1\end{smallmatrix}\right)\), initialized at \((1,1)\), gives \(P_0=2,\ P_1=5,\ P_{t+2}=2P_{t+1}+P_t\), proving the formula.

## 3. Exact least period and length scale

Rotate \(h^t(01)\) so the period word \(u\) starts just after a marker \(1\). Then \(u\) starts in \(0\) and ends in \(1\). The words
\[
                                0\,u^m\,1,\qquad m\ge1,
\]
avoid \(D_t\). The initial added \(0\) cannot start any encoded forbidden pattern or \(1000,110\). The terminal extra \(1\) sits directly after a \(1\), so cannot close a positive zero gap and hence cannot finish any new encoded forbidden pattern; the two new last adjacent \(1\)'s are not followed by \(0\). Neither end creates any other hygiene violation. The two one-letter ends are precisely left and right departures from the periodic phase. Hence they form a minimal periodic infinite antichain by [the original Lemmas 2–3](https://wrap.warwick.ac.uk/id/eprint/91011/7/WRAP-WQO-decidable-factorial-languages-Lozin-2017.pdf#page=7). For \(t=1\) this uses \(D_1=\{1000,110,10101,1001001\}\), \(u=00101\).

Conversely, an infinite periodic antichain in \(\operatorname{Free}(D_t)\) with repeated block \(v\) must have \(v^{\mathbb Z}\) avoiding \(D_t\), since every finite factor of \(v^{\mathbb Z}\) occurs in sufficiently many copies. If \(v\) is nonconstant, its length is at least \(P_t\) by §2. If \(v\) is all zeros, its fixed left stem cannot contain any \(1\): a last \(1\) there is followed by at least three zeros for large powers, contradicting avoidance of \(1000\). Thus the left stem is compatible and the words form a chain. If \(v\) is all ones, its right stem similarly cannot contain a \(0\), by \(110\), and the right-compatible words form a chain. This excludes every smaller period, even without imposing minimality. For the odd count add the forbidden word \(0000\), which is incomparable with all members of \(D_t\), and absent from the exhibited antichain (its initial zero run has length at most three). The minimum stays \(P_t\).

Finally the total length of \(D_t\) is \(\Theta(P_t)\). More precisely, if \(S_t\) is the vector of total zero and one occurrences across \(R_t\), and \(A=\left(\begin{smallmatrix}1&2\\1&1\end{smallmatrix}\right)\), then \(S_0=(2,2)\) and \(S_t=A S_{t-1}+(3,2+2t)\): each anchored encoding adds one final marker and there are \(|R_{t-1}|=2t\) of them. The \(D_t\) vector is \(S_t+(1,1)\). With \(\lambda=1+\sqrt2\) and positive left eigenvector \((1,\sqrt2)\), the ratio of total length to \(P_t\) therefore tends to
\[
 2+\lambda^{-1}\sum_{j\ge1}\lambda^{-j}(3+(2+2j)\sqrt2)
 =3+\frac{3\sqrt2}{2}.
\]
This follows either by diagonalizing the \(2\times2\) matrix (the other eigenvalue has modulus \(<1\)), or summing the PF component and bounding the other component by \(O(t)\). In particular no sublinear bound in the combined length of the forbidden words can hold in general, although the exact optimal constant is not claimed.