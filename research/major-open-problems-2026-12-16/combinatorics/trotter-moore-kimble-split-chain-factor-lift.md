# A product extension lemma for the Kimble split

**Same-package corollary, 19 December 2026.** This does not change or replace the [exact three-chain classification](trotter-moore-kimble-split-exact-three-chain-products.md). For a poset \(P\), write \(S(P)\) for its full Kimble split, with \(x^-<y^+\) if and only if \(x\le_P y\).

**Lemma.** For any nonempty poset \(P\) of finite split dimension and any nonempty chain \(D\),
\[
 \dim S(P\times D)\ \le\ \dim S(P)+1.
\]
To see this, lift each order in a realizer of \(S(P)\) by replacing each projected copy \(x^-\) or \(x^+\) by a contiguous block of all its \(D\)-levels. Use \(D^{\mathrm{op}}\) within the blocks in at least one lifted order. Add one order that first lists the levels in the order of \(D\), then within a level uses any linear extension of \(S(P)\). All these are lexicographic orders, so they are defined even for infinite chains. For different projected copies the lifted orders decide exactly the split comparison in \(S(P)\). If that comparison holds, the extra order keeps it exactly when the two levels are weakly ordered in the same direction. If the projected copies coincide but the levels differ, their two orders occur in the reversed-block order and the extra order, so the two copies are incomparable as required. Thus the intersection is \(S(P\times D)\).

**Corollary.** For every \(d\ge3\), a product of \(d\) nontrivial chains has split dimension exactly \(d\) if one factor has size two and a different factor has size at most three. Choose a third factor, apply the exact three-factor theorem, and add the other factors using the lemma. The lower bound \(d\) is the standard example given by the coordinate reversal pairs on a binary subgrid. In contrast, the [earlier all-ternary obstruction](trotter-moore-kimble-split-dimension-paths-and-grids.md) gives split dimension \(d+1\) when no factor has size two. The only regime left for general \(d\ge4\) is a unique binary factor and all others of size at least four. The three-factor obstruction alone does not settle that regime, because adding chain coordinates can affect the same-copy reversal requirements.
