# Finite checks for Boolean identities and common returns

From the repository root, run the following command with Python 3.11 or later. It needs only the standard library. Leave assertions enabled.

```sh
python -B checks/boolean_identities.py
```

## What the program checks

- **Sections 2 and 3 of the [note](../Boolean-identities-and-common-returns.md)**. The program checks the Fibonacci factors for indices 2 through 24 using words through index 26. It enumerates all binary tables on two and three points, computes Boolean ranks by finding minimum sets of row generators, and tests the gap products at the first positive rank equality if the run reaches one before zero. It checks that every full-rank relation contains a permutation.
- **Section 4**. For every binary Hall table on these sizes, the program selects one permutation inside each letter. Starting just after the common prefix, it explores all reachable products. At each product, appending a letter has the same effect as appending its selected permutation.
- **Section 6**. For every binary table on two and three points and every three-letter table on two points, the program constructs the return word as a product. For each gap, including the empty gap, it checks that the return permutes the image family and that raising the return to the stated common exponent fixes every member. The last column counts tables for which the word itself acts differently when repeated twice. It also checks the two-point example in the note.

For these small sizes the program can visit entire permutation groups with each next letter. This gives a concrete traversal for the tests. The polynomial length estimate in Section 4 relies on the proof using ordered pairs. The program does not test the order cover in Section 5 or the asymptotic lower bound.

## Output with Python 3.11.9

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
