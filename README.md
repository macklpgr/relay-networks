# Full throughput in two-hop relay networks

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/relay-networks/releases/tag/v1.0.1)

When can every source in a two-hop Gaussian network send one degree of freedom per antenna to its own destination? For balanced networks with constant real or complex gains, we give a criterion for each fixed pair of hop matrices. Both must be invertible. The first hop and the inverse second hop must have equal ranks after every finite replication of the ports with rational mixing on each link. The converse allows arbitrary strictly causal relay functions. For algebraic gains the criterion reduces to a finite test over the rationals. For scalar links it compares the polynomial identities of normalized gains on each connected component.

## Changes since [v1.0.0](https://github.com/macklpgr/relay-networks/releases/tag/v1.0.0)

Specified the conditional simulation law and expanded the finite-model converse. Simplified the block classification using the matrix-pencil criterion of Derksen and coauthors and gave a direct replicated-rank proof for scalar networks.

## Scope and verification

The criterion decides whether every user can attain one degree of freedom per antenna. It gives no formula for the smaller sum when the test fails. For exact gains in a common number field, Section 7 applies [Derksen et al., Theorem 5.2](https://arxiv.org/pdf/2109.09418#page=11) to the link matrices over the rationals. Section 8 shows how two copies distinguish √2 from √3 even though every one-copy rank agrees.

The simulation in Section 2 uses the bound on the diameter of compatible bins proved in Section 3 of [Grenfell’s earlier preprint](https://github.com/macklpgr/constant-interference/releases/tag/v1.0.1). Exact rational tests checked examples of the algebraic arguments. The full theorems remain written proofs.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean checks the one-leaf extraction, four-corner counts, multiplicity filtering and the subsequent image and rank counts. The later proof below includes the private quotients. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves the equivalence between equality of all rationally replicated ranks and the complementary row and joint off-diagonal rank tests for invertible arrays over a characteristic-zero field. It derives this criterion from finite counting hypotheses. Constructing the finite models, taking limits and proving the operational theorem remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/relay-networks/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0.

The [Lean code](lean/LICENSE) is available under MIT.
