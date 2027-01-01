# Replicated ranks in two-hop relay networks

These modules extend `Relay.lean` through the private quotients in Section 6 of *Full throughput in two-hop relay networks*. The algebraic equivalence is unconditional for invertible arrays. The converse from finite counts still needs witnesses from Sections 4–5.

## Algebraic results

**`Relay.replicatedRanks_iff`** in `RelayNetwork.lean` takes two linear equivalences A and B from the product of source spaces to the product of relay spaces. In the paper A = H and B = G⁻¹. The field has characteristic zero, both port index types are finite with decidable equality, and each source space is finite dimensional. The equivalences imply finite total relay dimension.

`Relay.replicated_apply` gives equation (1) with separate finite copy types at each port and rational weights on whole blocks. Zero dimensions and empty copy types are allowed. Equality of image dimensions for **every** test is equivalent to both conditions below. P denotes source projections and Q denotes relay projections transported back through the respective arrays.

- `Relay.Ports.RowRanks` compares the ranks of Qᵣ and Qᵣ(I − Pᵢ) for every r and i.
- `Relay.Ports.JointRanks` compares joint maps on any finite list of vector inputs. Each output in row r uses the same rational expression on both sides, built from QᵣPᵢQₛPⱼ with s ≠ r. Inputs may repeat across terms and outputs.

**`Relay.Ports.rank_formula`** and **`Relay.Ports.eliminate`** prove the Section 6 direction. Each private dimension is the row rank minus the complementary rank. The private contribution sums these dimensions times the scalar mixing ranks. For each matrix C, a rational D with CDC = C supplies the kernel generator I − DC. `residual_image` proves exact coverage and `Paired.outputs` removes the diagonal terms. In reverse, `expanded_nullity` introduces uniquely determined copies for QₛPⱼx. `padded_rank` handles unequal copy counts.

**`Relay.replicatedRanks_iff_compatible`** gives a finite special case. If all source projections commute with all transported relay projections for A, copied ranks agree exactly when B also satisfies these identities and `RowRanks` holds.

## Finite counting inputs

**`Relay.replicatedRanks_of_counts`** in `RelayConverse.lean` deduces the copied-rank condition from `Relay.Counts` under the same algebraic assumptions. No rank equality is assumed. **`Relay.fixed_rank_of_counts`** needs only the complementary row models and one joint model for the explicit residual pair of a prescribed test and chosen inner inverses.

- `RowModel` requires complementary row outputs on dense inputs to translate into a paired row set with bounded fibres over either entry.
- `JointModel` uses sequence pairs E and off-diagonal leaf slots. `Extraction` requires E nonempty, |E| ≤ NᵢFᵢ, fibre caps Fᵢ and the `Available` quotient, probe, multiplicity and graph inequalities on every subset meeting each round’s `wordLoss` threshold. `Relay.simultaneous` selects one common subset.
- On every subset meeting the final threshold, `Comparison` requires restricted tuples S with ∏ NᵢFᵢ ≤ b|S|. Their aggregate image size must be at most b times each projected full image size. Centred outputs must lie in mA − nA for the full additive aggregate A, with the explicit growth loss within budget.
- Both models require K⁴ < L, Lᴹ ≤ K|T|, projected image sizes ≤ KLᵈ and input fibre sizes times Lᵈ ≤ KLᴹ for each actual rank d. `Relay.Extraction.select` derives the joint paired fibre bounds via product counts, Plünnecke–Ruzsa growth and translation.

Lean does not construct the witnesses, prove tree density, derive the aggregate cover by clearing denominators, or pass to limits. Gaussian simulation, operational invertibility, achievability and Sections 7–8 remain outside this proof.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
