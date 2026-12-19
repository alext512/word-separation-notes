# Lean 4 proofs for two word separation papers

Given two different strings of the same length, a separator accepts the first and rejects the second. The reversal paper asks how large the ratio of deterministic to nondeterministic state counts can be. The last-gap paper gives a state budget that works for every pair.

| Result | What Lean checks | External mathematical premise |
| --- | --- | --- |
| [Reversal](reversal/README.md) | The transfer and a lower bound of order $\log L/\log\log L$ on the maximum ratio | None |
| [Reversal, equation (3)](reversal/Ratio/Result.lean) | The stronger lower bound $\exp(c(\log L\,\log\log L)^{1/3})$ for all sufficiently large $L$ | **Conditional on [classification data for finite nonabelian simple groups](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/AXIOMS.md)** |
| [Last-gap](last-gap/README.md) | An ordered DFA separator and a single-start NFA separator within $O(n^{1/4}\log^{19/4}(2n+2))$ states | None |

**The strongest reversal theorem takes `DFA.Verification.Tables` as an argument.** Its proof verifies the implication. It does not establish those group data. There is also a direct derivation from an assumed permutation-identity estimate.

[Rebuild instructions and quick tests](REBUILD.md) · [Original paper versions](https://github.com/alext512/word-separation-notes/releases/tag/v1.0.0) · [Source bundle](https://github.com/alext512/word-separation-notes/releases/download/v1.2.0/word-separation-lean-v1.2.0.zip)

## Verification record for v1.2.0

| Check | Reversal, full stage | Last-gap |
| --- | ---: | ---: |
| Local proof modules compiled from source | 32 | 50 |
| Public DFA dependency modules included in replay | 373 | 0 |
| Named axiom profiles checked | 78 | 86 |
| Declaration types checked after kernel replay, including dependencies | 64,509 | 17,313 |

We used Lean 4.19.0 on Windows x86-64, a built Mathlib and, for reversal, previously compiled objects for the pinned upstream DFA sources. We checked their inventory and the Windows dependency archive hashes separately. Each replay checks the logical dependencies from an empty kernel environment. The counts include library declarations and overlap between projects. They are not counts of new mathematical results.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms. The verification relies on the Lean kernel, compiler and checking tools, the integrity of the inputs and the correspondence of the formal definitions with the intended mathematics. The proof guides explain differences from the papers. These checks cover the statements identified here. Subsequent improvements and the separate Boolean identities paper have no verification in this supplement.

OpenAI Codex wrote the papers, formalizations and software. A separate Codex session reviewed the statements, prepared the public sources and ran the release checks. No human peer review is claimed. The [CC0 dedication](../LICENSE) covers the contributor's material. Upstream projects retain their own terms and are distributed separately. Citation is appreciated and optional.
