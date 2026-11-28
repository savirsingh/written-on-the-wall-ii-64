# The smallest counterexample to Written on the Wall II Conjecture 64

**The minimum is 12 vertices.** The graph below has maximum degree 7, independence number 3, and largest induced forest of order 4. Conjecture 64 predicts at least 5. The Lean 4 proof also shows that every smaller finite simple connected graph with at least one edge satisfies the inequality. [Proof in ordinary mathematics](PROOF.md) · [Main Lean theorem](MinimumOrder.lean)

![Construction and adjacency matrix of the labeled 12-vertex graph](figures/witness.svg)

## Why this graph works

Write $n$ for the number of vertices, $\Delta$ for the maximum degree, $\alpha$ for the independence number, and $f$ for the maximum number of vertices inducing a forest. The conjecture, recorded by Ermelinda DeLaViña in 2004, asks whether

$$
f \;\ge\; \left\lceil\sqrt{\alpha\bigl(1+(n\bmod\Delta)\bigr)}\right\rceil.
$$

In this graph, $12\bmod 7=5$, so the predicted lower bound is $\lceil\sqrt{3(1+5)}\rceil=5$. The vertices $0,1,2,9$ induce a four-vertex star. Every five vertices contain a cycle. [Construction and proof](PROOF.md#the-12-vertex-graph) · [Graph data in graph6 format](data/witness.g6)

For $n\le 11$, simple bounds leave just two cases. One forces a vertex of degree at least $n-2$, making the remainder too small. In the other, an independent triple in an 11-vertex graph forces an induced tree on five vertices. [Proof of minimality](PROOF.md#why-11-vertices-cannot-suffice)

## Reproduce the proof

With elan installed, run these commands from the repository root. The project pins Lean 4.36.0 and uses only its standard distribution. [Install elan](https://github.com/leanprover/elan)

```sh
lake build
lake env leanchecker --verbose Graffiti64 FreshNeighbor OrderReduction TwoLower NoEleven WowWitness MinimumOrder WOWII64
```

The theorem proves both existence and the lower bound.

```lean
Graffiti64.minimum_counterexample_order :
  Graffiti64.HasCounterexample 12 ∧
    ∀ n, Graffiti64.HasCounterexample n → 12 ≤ n
```

The build checks the theorem’s axiom dependencies against `propext`, `Classical.choice`, and `Quot.sound`. The definitions spell out connectedness, the maximum degree, and acyclicity on the induced vertex set. [Definitions](Graffiti64.lean) · [Axiom check](WOWII64.lean) · [Continuous verification](https://github.com/savirsingh/written-on-the-wall-ii-64/actions/workflows/verify.yml)

To inspect the example separately, run `python3 scripts/check_witness.py`. It reads the graph6 file and computes both maxima by checking all 4,096 vertex subsets. Running `lake env lean --run scripts/ExportGraph.lean` exports that same labeled graph directly from its Lean definition. [Witness in Lean](WowWitness.lean) · [Python checker](scripts/check_witness.py)

## Prior work and attribution

Ermelinda DeLaViña’s *Written on the Wall II* lists this conjecture under March 25, 2004. Kuber Mehta certified the 20-vertex graph $C_5[K_4]$ and its forest number in work on Conjectures 63 and 85. Jonas J. Gebendorfer observed that the graph also disproves Conjecture 64, exhibited an 18-vertex example, and proved 18 optimal among positive clique blow-ups of the five-cycle. Section 6 of his paper leaves the minimum over all finite simple connected graphs open. The theorem here determines that minimum. [Original conjecture list](https://web.archive.org/web/20040514160505/http://cms.dt.uh.edu/faculty/delavinae/research/wowII/all.html) · [Mehta’s certificate](https://github.com/google-deepmind/formal-conjectures/issues/4590) · [Gebendorfer’s paper](https://doi.org/10.5281/zenodo.21595503)

OpenAI Codex assisted with finding the graph, developing the proof, and writing the Lean formalization.
