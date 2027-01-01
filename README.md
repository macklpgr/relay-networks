# Full throughput in two-hop relay networks

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/relay-networks/releases/tag/v1.0.0)

When can every source in a two-hop Gaussian network send one degree of freedom per antenna to its own destination? For balanced networks with constant real or complex gains, we give a criterion for each fixed pair of hop matrices. Both must be invertible. The first hop and the inverse second hop must have equal ranks after every finite replication of the ports with rational mixing on each link. The converse allows arbitrary strictly causal relay functions. For algebraic gains the criterion reduces to a finite test over the rationals. For scalar links it compares the polynomial identities of normalized gains on each connected component.

## Scope and verification

The criterion decides whether every user can attain one degree of freedom per antenna. It gives no formula for the smaller sum when the test fails. The finite decision procedure assumes exact inputs in a common number field. Section 2 uses the simultaneous encoding lemma of [Grenfell’s earlier preprint](https://github.com/macklpgr/constant-interference/releases/tag/v1.0.0). Exact rational tests checked examples of the algebraic arguments. The proofs have not been formally verified.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/relay-networks/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0.
