# Finite fast for doubly optimal Kronecker squares

This optional exact replay caches hot signed border-strip edge lists; the underlying recurrence and finite certificate are identical to the standalone [plain verifier](kronecker-refined-hstz-finite-verifier.md). After saving the [fast verifier source](kronecker-refined-hstz-verify-fast.js) as `verify-fast.js`, run `node --max-old-space-size=4096 verify-fast.js --fixed 64 13,10,8,7,6,6,4,3,2,2,1,1,1` for the largest fixed check. The optimized driver was used for degrees 62–64, and also matched plainly verified degrees 54, 57 and 60. The two independent modular tests at 64 intentionally reuse the same edge lists.

The theorem, recurrence, and table of completed checks are in [the finite lemma](kronecker-refined-hstz-finite.md). The recurrence extends [OpenAI, *Universal Tensor Squares for Symmetric Groups*, §7 and Appendix B](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=29) from the ordinary square to the two flip eigenspaces.

[Download the fast verifier source.](kronecker-refined-hstz-verify-fast.js)
