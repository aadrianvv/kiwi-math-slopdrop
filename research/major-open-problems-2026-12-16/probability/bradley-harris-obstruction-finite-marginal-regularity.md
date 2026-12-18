# Finite-marginal regularity in the Bradley counterexample

Short same-package companion to [the main Bradley counterexample](bradley-one-dependent-no-harris-representation.md). Let the length-\(r\) layer \(Z^{(r)}\) and base-four digit concatenation be as in §§2–3 there.

**Corollary.** For every prescribed \(K\ge1\), there is a strictly stationary 1-dependent real process with no instantaneous observation representation by a strictly stationary Harris recurrent Markov chain, such that every \(K\) distinct sites are independent uniform variables on \([0,1]\). In addition, every finite-dimensional marginal is absolutely continuous, with a bounded piecewise-constant density. The latter assertion already holds for the original all-even-layer example.

For the example at \(K\), retain only layers at even lengths \(r>K\), concatenating their digits in increasing length and then increasing offset, as in the original construction. If any \(k\le K\) distinct sites are observed, each block in each retained phase misses some site. Every observed share is therefore an independent uniform digit, jointly over the observed sites, all phases and all scales. In particular the \(k\) real variables are independent uniform. The same independence argument for two separated sets as in the original theorem proves 1-dependence without any bound on their cardinalities.

For any \(k\) distinct sites, even if \(k>K\), split the digits into a prefix from scales \(r\le k\) and a tail from scales \(r>k\). Write \(L=\sum_{r\le k}r\), summed only over retained lengths. No phase block at a tail scale can be fully observed; hence the tail digits at all \(k\) sites are mutually independent uniform and independent of their prefixes. Conditional on the \(k\) prefixes, the \(k\)-dimensional law is uniform on the associated base-four product box of side \(4^{-L}\). This gives a piecewise-constant density bounded by \(4^{kL}\), including \(L=0\) when there is no prefix. This argument also applies if all even lengths are retained.

It remains to check that the chain cannot choose its minorization length among discarded scales. Let
\[
       \pi(dx)P^m(x,dy)\ge c\,\nu(dx)\nu(dy)
\]
be the endpoint minorization of any hypothetical stationary Harris chain from §1 of the main proof, with \(\nu\) a probability measure. Then \(\pi\ge c\nu\). For \(b=d\nu/d\pi\), disintegration gives \(P^m(x,dy)\ge cb(x)\nu(dy)\) for \(\pi\)-almost all \(x\); its exceptional set is also \(\nu\)-null. In particular \(d_0:=\int b\,d\nu\) is positive and finite since \(0<b\le c^{-1}\) \(\nu\)-almost everywhere. Inductively, keeping only the minorized transitions at every step,
\[
        \pi(dx)P^{jm}(x,dy)
           \ge c^j d_0^{\,j-1}\,\nu(dx)\nu(dy)
           \qquad(j\ge1).
\]
The induction integrates intermediate states against \(\nu\), so the same null-set choice suffices throughout. Choose \(j\) with \(r=2jm>K\), a retained length. Applying the adjacent-word lemma of §1 at gap \(jm\) to the projection onto length-\(r\) digits gives a positive chance of an equal pair of adjacent \(r\)-words. The retained length-\(r\) layer forbids that equality. This contradiction verifies the corollary.

The independence is at every fixed finite order separately; making one process independent at all orders would make it i.i.d. and trivially Harris-Markov representable. No new problem or ranking separate from Bradley Question 6 is claimed.
