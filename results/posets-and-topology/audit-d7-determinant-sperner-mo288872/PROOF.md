> **ID:** `Audit D7` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2017
> **Target / Source:** [Zach Teitler, MathOverflow 288872 Q2](https://mathoverflow.net/questions/288872/poset-of-nonvanishing-minors-of-a-matrix)
> **Verification Status:** ✅ Full ranked claim · [Lean 4 alternative witness](../../../formalization/KiwiLean/AuditD7/RationalWitness.lean)
> **Supporting Proofs:** [`supporting/root-determinant-sperner-audit.md`](supporting/root-determinant-sperner-audit.md)
> **Scope & Prior-Work Credit:** Scoped strictly to ordinary unweighted determinant minors (MO 288872 Q2), not Q1 or permanent layers (the permanent version is already proved in lefttosolve2/open-math-agents). The ranked theorem uses the explicit rational construction. The supporting audit separately discusses a characteristic-two witness and a field-by-field extension.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and not peer-reviewed; the full ranked claim has a kernel-checked alternative witness.

---

# The ordinary determinant-minor Sperner property is false (MO288872)

A counterexample exists over the rationals, and can be made an integer matrix by clearing denominators. This answers exactly the determinant instance of question 2 in [Zach Teitler, MO288872 (2017)](https://mathoverflow.net/questions/288872/poset-of-nonvanishing-minors-of-a-matrix). An explicit antichain exceeds *every* rank size. The source's separate questions about describing width in general and classifying realizable posets are not answered. This is not a permanent counterexample, nor just a failure of normalized matching. It is consistent with the earlier strongly Rayleigh support and determinant-squared weighted results in Wave42.7.

## Lean verification

The [Lean proof](../../../formalization/KiwiLean/AuditD7/RationalWitness.lean) checks the full ranked statement using a direct 15-row integer seed, rather than formalizing the sevenfold series construction below. The seed retains the Huh–Schröter–Wang row types with unequal multiplicities; its nonzero five-column and six-column minors are certified in Lean's kernel. If each of the five mandatory columns has `L` labeled copies and the optional column has two, the checked antichain contains `956 L^5` minors. Every rank contains at most `952 L^5 + 2^15 * 3 * ((L+1)^5-L^5)`, strictly fewer for `L ≥ 2^23`. The rational version is checked via the integer-to-rational embedding. This verification covers neither permanent minors nor other fields.

A [separate exact replay](checks/direct-witness.py) counts every layer by column type at `L = 679`, giving a 15 × 3,397 witness. This smaller replication factor is not claimed to be kernel-verified and is not an input to the Lean proof.

## 1. A rational seed with positive correlation

Use Example 2 / Definition 20 of [Huh–Schröter–Wang, *Correlation bounds for fields and matroids*](https://arxiv.org/pdf/1806.02675). For completeness, on the 12 elements consisting of e, f and five disjoint pairs, take the rank-six transversal matroid of the following six sets: the whole ground set and, for each pair, the pair together with f. Represent it by six rows (one per set), one column per element, zeros off incidence, and entry 2^(2^s) at each allowed incidence for distinct integers s≥0. A square determinant has one term per matching, with distinct powers of 2; its largest term in absolute value exceeds the sum of all smaller distinct powers. Therefore each six-set is a basis exactly when it supplies a transversal.

The basis counts, with rows indexed by whether e is present and columns by whether f is present, are

| | f present | f absent |
|---|---:|---:|
| e present | 80 | 32 |
| e absent | 192 | 80 |

If e is present it fills the whole-set slot. Thus if f is present one of five pair slots uses f and the other four have two choices each; if f is absent all five have two choices. If both e,f are absent one pair is doubled (5·16 possibilities). If f alone is present either all five pairs are single (32 possibilities), or one is empty, one other is doubled, and the remaining three contribute one each (5·4·8 possibilities). Write a=272 for the number of bases containing f, b=112 for those avoiding f, and p=80/272, q=32/112 for the two conditional probabilities of e. Then p>q.

## 2. Equalize two adjacent rank coefficients while retaining the correlation

Take k=7 copies of this matroid joined by series connection at the common port f. This means the dual of the parallel connection of the duals of the copies. Here is a direct constructive verification that this is rationally representable and has the claimed bases. For any full row rank rational representation, use a row basis of its rational nullspace to represent the dual: maximal minors on complementary labels vanish simultaneously by the orthogonal-complement criterion. In each copy of the dual, put the f column on a coordinate axis. Place all these columns on one common axis, keeping the other coordinate spaces separate for the seven copies. Only one common f is retained. The combined column span is the common axis plus all seven quotient spaces. With f present, an independent spanning choice requires a projected basis in each quotient. With f absent, each copy still needs a projected spanning set, and to meet the full dimension exactly one copy takes one extra element. In the copy with the extra element, that choice must be a full basis before gluing (its span supplies the common axis); the other copies must each project to a basis. These conditions also suffice, by projection and the independence of the coordinate spaces. This describes the parallel connection. Dualizing again by a rational nullspace gives the desired series connection N.

By complementing the choices just described, the bases of N without f independently choose a base avoiding f in each of the k copies. The bases with f choose precisely one distinguished copy that uses a base containing its local f (then strip this local f); all other copies choose a base avoiding their local f; add the single common f. The mode in the latter case is uniquely determined by the sizes in the copies, so these descriptions count without multiplicity. For the new counts B (f absent) and A (f present),
   
```math
B=b^k, A=k a b^{k-1}, \quad A/B=7 \cdot 272/112=17=:T.
```

Let e₁ denote e in the first copy. Given that f is absent, its conditional probability is q. Given that f is present, the distinguished copy is uniform, so this probability is p′=(p+(k−1)q)/k > q. This calculation uses the uniform basis measure. There are 77 nonport elements and the rank is r=42, as seen from the no-f bases.

## 3. Turn the positive correlation into an ordinary antichain

Use the preceding rational representation of N and choose coordinates such that its f column is the last coordinate vector. Delete f and transpose. We get a 77×42 matrix D, where the 41 **mandatory** columns correspond to the projected coordinates mod f, and the last column is **optional**. Replace each mandatory column by L labeled copies and the optional column by T=17 labeled copies; denote the resulting matrix by D(L). An invertible minor cannot use two columns of the same type. Call a minor leading if it uses all 41 mandatory column types.

A leading minor of size r−1 uses exactly those 41 types and corresponds in its row set to a basis of N/f, that is, a basis of N containing f with f stripped. Its rank has A L^(r−1) leading minors. A leading minor of size r uses also the optional column and its row set is a basis avoiding f; its rank has T B L^(r−1)=A L^(r−1) leading minors. No other rank has leading minors.

Take all leading size-(r−1) minors whose row set contains e₁, together with all leading size-r minors whose row set omits e₁. Within a rank distinct elements are incomparable. Across ranks the necessary row containment fails, so this is an antichain. Its size is

```math
(A p' + T B (1-q)) L^{r-1} \\
= [A + A(p'-q)] L^{r-1}.
```

The strictly positive difference coefficient A(p′−q) is an integer because the two terms in the difference are basis counts with integer multiplicities. Across all ranks, the number of nonleading minors is at most 2^(77+41)·18·L^(r−2)<2^123 L^(r−2): choose a row set, a subset of mandatory types, either no optional or one of its 17 copies, and at most L^(r−2) mandatory copy choices. Thus for instance L=2^124 ensures the displayed antichain is larger than every rank, including ranks other than r−1 and r. This is a finite construction, not a heuristic search. Clear all denominators by one positive integer scalar to preserve every minor's nonvanishing and obtain an integer example.

## Scope of credit and priority

Positive correlation in the seed is prior (credited above), as are representable matroid duality and series/parallel gluing. The argument here is the transfer from positive correlation to an actual excess over the largest rank: series gluing for exact coefficient equalization and column replication to suppress all other ranks and lower-order terms. The original source has no determinant answer in its visible thread. [The Left to Solve entry](https://lefttosolve.com/p/mo-288872) and its [merged proof](https://github.com/lefttosolve2/open-math-agents/pull/42467) formalize a counterexample for **permanents** only, not for determinants. Targeted searches for the source ID, exact wording, determinant linking-system Sperner, and agent formalizations have not found the determinant counterexample. That is a bounded novelty check, not a certification of priority.

Native GitHub searches for the source ID and exact name found [the initial formalization](https://github.com/lefttosolve2/open-math-agents/pull/38497) expressly choosing permanents. The newer [Dec. 8 batch](https://github.com/lefttosolve2/open-math-agents/pull/225581/files) still proves its inequality using `permanentLayer` over F₃. Neither anticipates the result here.
