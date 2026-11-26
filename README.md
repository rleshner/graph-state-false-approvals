# How often can a circuit falsely certify quantum recovery?

Robert Leshner · November 2026

In graph-state quantum secret sharing, each player holds a share of one qubit. Suppose each share survives independently with probability $p$. A **false approval** occurs when Ganguly’s matroid circuit rule approves the surviving players even though they cannot reconstruct the secret qubit. How often can this happen, counting *all* trials? [Paper (PDF)](paper/false-approvals.pdf) · [LaTeX source](paper/false-approvals.tex)

## The result

Fix one dealer and consider all finite connected simple graphs with at least one player, at least one approved group, and the property that every two approved groups share a player. The exact supremum of the false-approval probability over these graphs is

| Probability a share survives | Supremum of false-approval probability |
| --- | --- |
| $p=0$ or $p=1$ | $0$ |
| $0<p\leq 1/2$ | $p$ |
| $1/2<p<1$ | $1$ |

At 50% survival, at most half of all trials can yield a false approval. Even at 51% survival, a suitable graph can make the rate exceed 99.9%. For every $0<p<1$, a sequence of finite graphs approaches the stated value, although each individual graph falls strictly short. [Formal statement](Challenge.lean) · [Proof](Solution.lean) · [Strict finite bounds](Proof/SharpBounds.lean)

One explicit construction has **5,134 players**. If each share survives with probability **60%**, the false-approval probability is **at least 99.0028%**. Lean verifies both the player count and the probability bound. [Finite example](Proof/FiniteGraphExample.lean)

## Checking the proof

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root. The toolchain and Mathlib dependency are pinned.

```sh
lake exe cache get
lake build
```

`Challenge.lean` is the statement prepared for independent comparison and contains one deliberate `sorry`. The completed proof is in `Solution.lean`. On Linux with Bubblewrap installed, run `lake env lake comparator --config comparator.json` to check the theorem against the separate statement. [Comparator configuration](comparator.json)

Lean proves the result from graph conditions on stabilizer words. Their interpretation as circuit approval and recovery of an arbitrary qubit uses Proposition 5 and Theorem 9 of Sayantan Ganguly’s paper. [Ganguly’s paper](https://arxiv.org/html/2611.27300v2#S4)

## Authorship and license

Robert Leshner directed the project. All mathematical work, writing, and Lean formalization were completed by OpenAI Astra 6.2. The paper and code are released under the MIT license. [Formalization metadata](formalization.yaml) · [License](LICENSE)
