# Source and scope

[Erdős, *Some unconventional problems in number theory*, Astérisque 61 (1979), pp. 73–82, p. 75](https://www.numdam.org/item/AST_1979__61__73_0.pdf#page=4) raises the problem of locating the mode of the kth-divisor density and announces a location estimate that is incorrect. This concerns the ordered list of **all** positive divisors, not the order of prime factors. [Erdős–Tenenbaum, *Sur les densités de certaines suites d'entiers*, PLMS 59 (1989), 417–438](https://www.renyi.hu/~p_erdos/1989-36.pdf) give the finite-prime density formula and preliminary bounds. [Tenenbaum's later survey, pp. 12–13](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=12) describes the correction and the subsequent result.

[De la Bretèche–Tenenbaum, *Sur les lois locales de la répartition du k-ième diviseur d'un entier*, PLMS 84 (2002), 289–323, Theorems 1.1 and 1.2](https://tenenb.perso.math.cnrs.fr/PPP/d_k%28n%29.pdf#page=4) ([publisher](https://doi.org/10.1112/plms/84.2.289)) already prove the leading location \(\log d=(\frac12+o(1))LU\). With the notation of [the proof](PROOF.md) their exact-rank mass bounds give
\[
 U+\tfrac12 V-\tfrac12 W-O(1)
 \ \le\ -L^{-1}\log M_k\ \le\
 U+\tfrac12 V+W+O(1).
\]
Their location bounds allow a lower displacement of order \(L\sqrt{UV}\) below \(\frac12 LU\) and an upper displacement of order \(LUW/V\) above it. They also prove a lower bound on the divisor count of every mode. Their [(3·44)](https://tenenb.perso.math.cnrs.fr/PPP/d_k%28n%29.pdf#page=34) estimates the maximum mass in the wider window \(k/2<j\le 2k\) to error \(o(LV)\) in its log, not the \(\Theta(LW)\) term or the finer \(o(L)\) error. Their §3.4 supplies the primorial, harmonic auxiliary products and recursive rank-calibration framework, with a polynomial-in-\(k\) calibration cost.

The new contribution is the \(+\frac12 W\) term for exact-rank mass (where \(W=\log_4 k+o(1)\)), confinement of every maximizing divisor to a positive displacement of order \(LU/V\), and the corresponding divisor-count estimate. The rank-window theorem gives an \(o(L)\) error, an explicit location rate function, and a worst-rank common-divisor optimum across a dyadic block for any allowed window width. A density-one estimate for individual ranks is separate from the all-rank bounds. Neither the \(O(L)\) term in the exact-rank mass nor the limiting scaled location of its maximizing divisors is determined.

The newer [Wang–Crapis preprint, arXiv:2605.08542](https://arxiv.org/abs/2605.08542) concerns unimodality for the kth **prime** divisor, a different statistic. No earlier exact match to the retained refinements surfaced in the targeted English and French searches or public catalogue checks.
