# Finite counting in two-hop relay networks

[Relay.lean](Relay.lean) checks part of the rank necessity proof in Section 5 of *Full throughput in two-hop relay networks*. The main result, `Relay.leaf_from_probes`, extracts a large set of **original words** on which one leaf has a small full difference set. All estimates are finite inequalities over natural numbers. The additive results work in arbitrary abelian groups.

## Replay

Use Lean 4.37.1 and an existing build of mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, including its dependencies. From this directory run

```sh
./replay.sh /absolute/path/to/.lake/packages
```

The argument is the directory containing `mathlib` and its sibling packages. The script uses the standard Elan toolchain location or the executable specified by `LEAN_BIN`. It checks the Lean version, requests nice 10, and runs Lean with `-j1 -DwarningAsError=true`. It uses the supplied compiled packages directly, without Lake, downloads or revision checks. The caller supplies the pinned build. The main declarations print their dependencies on Lean's standard axioms.

## What is proved

**Restricted sums.** Let a bipartite graph have at most N vertices on each side and E edges, with N positive and N² ≤ K E. If S contains all edge sums, `restricted_sums` finds parts A and C with

- N² ≤ 4 K² E(A,C)
- |A + C| N² ≤ 512 K⁶ |S|³.

Here A + C uses every pair. The proof counts wedges and bad pairs together to select a neighbourhood. After trimming endpoints, `walk_rectangle` counts length-three walks using the original graph for the middle vertices. Three edge sums recover the endpoint sum, and with the endpoints fixed they recover the walk. `difference_bound` proves |A − A| |C| ≤ |A + C|² by a separate injection.

**One off-diagonal leaf.** Let X index words, Y index tuples of other words, and f and g give their paired contributions. The graph has E > 0 edges and on each edge f(x) + g(y) belongs to the paired row set Q. The inputs to `leaf_from_probes` are

- positive fibre caps F and H for f on X and g on Y,
- a quotient label q with q(f(x) + g(y)) = q(g(y)) on the entire product,
- a probe p with at most D elements of Q for each fixed pair of labels (q,p), and |p(Q)| D ≤ N,
- positive N and a loss K satisfying (|X| |Y|)² |q(g(Y))| N² F H ≤ K E³.

Writing J = 2K, the theorem produces Z ⊆ X with

- N F ≤ 4 J³ |Z|,
- N ≤ 4 J² |f(Z)| and |f(Z)| ≤ N,
- |f(Z) − f(Z)| ≤ 4 J² (512 J⁶)² N.

`four_corners` fixes a base edge with at least E³ / (|X| |Y|)² opposite pairs satisfying all four edges. Mixed corners put the relevant values in translates of quotient classes of Q. The proof selects a class by counting original pairs, discards left values with too few preimages, applies the walk bound to distinct values, then pulls back to words.

For the paper's k leaves, leaf rank a and row rank d, the intended exponents of N, F, H and the quotient count are a, M−a, (k−1)M−d and at most d−a. Thus with |X| |Y| and E both of exponent kM, K can be taken subpower. This interpretation of the finite estimates is external to Lean.

**Further counting steps.** For an additive map f and S ⊆ A, `dense_image` proves |f(B)| |S| ≤ |B − A| |f(S)|. For an additive projection π, `translated_fibre` proves |π(A)| |B ∩ π⁻¹(z)| ≤ |A + B|. Finally `equal_ranks` compares two projections of the same paired output on T. It assumes Lᴹ ≤ K |T| and K⁴ < L. For each proposed exponent d it requires projected image size ≤ K Lᵈ, input fibre size times Lᵈ ≤ K Lᴹ, and paired-image fibre size ≤ K. It proves the two exponents coincide.

## Scope

The graph, probe counts, multiplicity bounds and density are inputs. The file does not construct the finite model from noisy codes, prove tree recombination density, or derive probe bounds from linear algebra. The extraction covers one leaf. Iteration over leaves, asymptotic limits, Plünnecke–Ruzsa growth, the assembly of rational tests and elimination of private quotients remain outside the verification. The rank comparison treats ranks as supplied integer exponents. This is a partial verification of the converse.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
