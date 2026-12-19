# Finite checks for Boolean identities and common returns

Run these commands from the repository root with Python 3.11 or later. They use the standard library. Leave assertions enabled. Section numbers below refer to the [second edition](../Boolean-identities-and-common-returns.md) unless specified.

```sh
python -B checks/overlapping_returns.py
python -B checks/encoded_identity.py
python -B checks/reflection_walk.py
python -B checks/boolean_identities.py
```

## Overlapping returns and minimum cuts

[overlapping_returns.py](overlapping_returns.py) checks Section 8 for every nonempty binary word $W$ through length 13 and every distinct nonempty factor $w$ that meets the hypothesis. It finds 69,600 qualifying pairs, including 20,506 with material at both ends outside the occurrence span. For all 510 nonempty markers through length 8 it also enumerates first returns through length $|w|+1$ and checks attainment in both orders.

For Sections 2 to 4, a dynamic program minimizes the cost of the cut layer by layer and retains the least optimal side. A separate search propagates sets of distinct occupied states, checking the path count. For each eligible return the program checks nesting of the two sides and looks for a permutation in the relation between cuts. It compares all intermediate products through three returns, including the empty product, with direct evaluation of the word. The 17 cases per table use the two shortest returns to each word of lengths 1 to 3 and three additional examples.

| Degree | Tables | Individual steps | Overlapping steps | Shared cut vertices | Product comparisons |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2 | All 256 | 5,607 | 1,734 | 0 | 39,315 |
| 3 | 300 sampled | 8,280 | 2,529 | 70 | 58,708 |
| 4 | 160 sampled | 4,775 | 1,422 | 77 | 34,109 |

Samples use Python's `Random(107)` in sequence. The shared-vertex column sums intersection sizes. The counts in this file are from Python 3.11.9.

## A direct identity test

[encoded_identity.py](encoded_identity.py) uses a small Hall identity to isolate Section 4. Set $M$ to the least common multiple of 1 through $n$ and $t$ to the larger of 1 and $n-1$. Compare

```math
(0^M 1^M)^t,\qquad(1^M 0^M)^t.
```

On Hall tables both powers contain the identity. Either product realizes the reflexive transitive closure of their union, since a simple path uses at most $n-1$ edges and each round can supply one edge. The script first checks the raw pair, then directly reads every letter of both encodings from Section 4, without computing cuts. It also checks distinctness and matching counts.

| Degree | Input length | Encoded length | Hall tables | Raw disagreements on all tables | Encoded agreements / total |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 18 | 1 | 0 | 4 / 4 |
| 2 | 4 | 79 | 49 | 80 | 256 / 256 |
| 3 | 24 | 1,012 | 61,009 | 140,310 | 262,144 / 262,144 |

## Partial reflections and records

[reflection_walk.py](reflection_walk.py) compares surviving starts with walk width for every word through length 10 and degrees 1 to 12. It evaluates every order history through level 13 for degrees 1 to 15 by composing partial maps, giving 245,745 comparisons including level zero. It separately builds the actual words through level 7, checks their two shortest returns, counts, widths and occurrence in the sequence of Section 10, and checks 50,234 phase cases. It computes the records through 20,000 by integer square roots.

```text
0, 1, 3, 8, 20, 49, 119, 288, 696, 1681, 4059, 9800
```

## Hall prefixes, common returns and the earlier construction

[boolean_identities.py](boolean_identities.py) is unchanged from the [first edition](https://github.com/alext512/word-separation-notes/releases/tag/v1.1.0).

- **Sections 2 and 3 of the first edition** The program checks the Fibonacci factors for indices 2 through 24 using words through index 26. It enumerates all binary tables on two and three points, computes Boolean ranks by finding minimum sets of row generators, and tests the gap products at the first positive rank equality if the run reaches one before zero. It checks that every full-rank relation contains a permutation.
- **Section 5** For every binary Hall table on these sizes, the program selects one permutation inside each letter. Starting just after the common prefix, it explores all reachable products. At each product, appending a letter has the same effect as appending its selected permutation.
- **Section 7** For every binary table on two and three points and every three-letter table on two points, the program constructs the return word as a product. For each gap, including the empty gap, it checks that the return permutes the image family and that raising the return to the stated common exponent fixes every member. The last column counts tables for which the word itself acts differently when repeated twice. It also checks the two-point example in the note.

For these small sizes the program can visit entire permutation groups with each next letter. This gives a concrete traversal for the tests. The polynomial length estimate in Section 5 relies on the proof using ordered pairs. These finite checks do not test the order cover in Section 6 or establish asymptotic bounds.

### Output with Python 3.11.9

```text
Fibonacci factors through index 26
n=2 rank checks=256
n=2 Hall pairs=49
n=2 m=2 return checks=256 non-idempotent=2
n=2 m=3 return checks=4096 non-idempotent=0
n=3 rank checks=262144
n=3 Hall pairs=61009
n=3 m=2 return checks=262144 non-idempotent=978
```

The counts refer to ordered tables. A table on three points with two letters has 18 independent Boolean entries, giving 262,144 possibilities. The Hall pairs form a subset of those tables.
