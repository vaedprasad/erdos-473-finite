# Prime-sum permutations of the integers from 1 to n

**Vaed Prasad** — Lead author and project maintainer

**Codex** (OpenAI, `gpt-6.2-astra`) — AI research assistant

**Contributions.** Working with Vaed Prasad, Codex **co-developed the solution** and **co-constructed the formal proof**. Vaed selected the finite Erdős 473 problem and directed the investigation toward a proof covering every $n \ge 2$. Codex worked out the mathematical derivations, generated the finite certificates, and wrote the Lean implementation. Lean’s kernel verified the theorem.

For each integer $n \ge 2$, the numbers $1,\ldots,n$ can be arranged so that two consecutive entries always sum to a prime. The theorem concerns a path. Its two ends may have composite sum. Segal also asked a separate question about a permutation of all the positive integers.

**Cite the accompanying paper.** Vaed Prasad (2026). *Prime-sum permutations of {1, …, n}*. Zenodo. [DOI 10.5281/zenodo.24611302](https://doi.org/10.5281/zenodo.24611302)

[Challenge.lean](Challenge.lean) states the finite theorem independently. [Solution.lean](Solution.lean) proves the same declaration, `Erdos473.erdos_473.variants.finite`. The entries are a permutation of `Fin n`; adding one to each entry gives the labels $1,\ldots,n$. The hypothesis $k+1<n$ selects precisely the consecutive pairs. This matches the [finite variant in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/473.lean#L55).

## How the construction works

Join two distinct labels $x,y$ by an edge when $x+y$ is prime. A permutation as in the theorem is a path visiting every label exactly once. The induction proves a stronger statement because a partially built path can have many pieces.

Fix the final order $N$. At an intermediate order $n$, keep $k$ disjoint paths. Together they cover all labels from $n-2k+1$ to $N$. Their endpoints are exactly the last $2k$ labels of $1,\ldots,n$, paired across the two parity classes in an arbitrary matching. We start with $n=N$ and no paths. A successful completion has to visit all the unused labels and keep every existing path.

For a prime $p$, reflection sends $x$ to $p-x$ along a legal edge whenever both labels are available. Alternating two nearby reflections lays down paths across a whole interval. If there are too many paths, a third reflection lets us join some of them. A join that closes an isolated cycle would lose those labels to the final path. Independent choices of attachment points avoid this for every possible pairing of the old endpoints. Each move reduces $n$, and carries enough information about the endpoints to apply the induction again. [Path construction](Erdos473/Paths.lean) · [Prime clusters and induction bounds](Erdos473/Clusters.lean)

For large orders the proof bounds the number of ordinary primes in the last thirty-fourth of an interval. For every integer $M\ge 90953418231753380142$, the interval $(33M/34,M]$ contains more than $0.0127M/\log M$ primes. A weighted sum of log-factorials supplies the lower bound, with an interval sieve controlling the error. Lean checks an integer certificate for 125,000 terms of that error. The lower bound supplies the pairs or triples of reflection primes with the spacing needed by the induction. [Prime estimate](Erdos473/PrimeCount.lean) · [Sieve](Erdos473/Sieve.lean)

Below that threshold, 288 overlapping ranges supply explicit primes for the descent. Primality certificates share smaller prime factors. At orders at most 56, the remaining boundary has at most three paths. A finite schedule lists every unused vertex and every existing path, chooses the direction of each path, and checks each new join. This closes the induction for the empty starting boundary at every $N\ge2$. [Finite descent and certificates](Erdos473/Finite.lean)

## Reproduce

Install the Lean toolchain pinned in `lean-toolchain` using elan. From this directory run:

```sh
lake exe cache get
lake build Challenge Solution
```

The `sorry` in the Challenge is the statement hole for Comparator. The Solution has its own declaration and never imports the Challenge. [Comparator targets and axiom policy](comparator.json) · [Palomar verification workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/046554302064b2c83c2b924bea6db87fc5900c68/.github/workflows/submission.yml)

The original [LeftToSolve submission](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6801) packages the construction as a single file for its pinned Lean 4.33.1 checker. This repository organizes the proof by its mathematical dependencies for verification on Lean 4.35.0. Its [metadata](formalization.yaml) records the source, automation, and review history.
