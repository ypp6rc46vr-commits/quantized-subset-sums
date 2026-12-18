# Exact recovery from quantized subset sums with adjustable offsets

Jiming Zhang · Notes on version 1

The algorithm recovers every binary string without error using unit-weight subsets. The subsets may be prepared in advance. The offset used to compare an unknown remainder can depend on earlier replies. The randomized lower bounds assume a worst-case query cap and success probability bounded away from zero on **uniform inputs**. The paper does not determine the leading constant when \(n/h^2\) converges to a positive finite value.

## Reading the proofs

- In Proposition 2 the replies use half-open bins. The projection uses the closure to attain the nearest point. \(H_2\) denotes Shannon entropy in bits. The posterior-mean argument controls an expectation. The projection argument controls each path and gives the finite binomial bound.
- In Lemma 3 first compute \(k=\lfloor\log_2 m\rfloor\). If \(k<2\), use singletons before evaluating \(\log_2 k\). Otherwise compute the block parameter and also use singletons if it is below one.
- The initial error bound \(36h^2\) applies separately to each detecting row. A local correction may be wrong outside its radius. The alternating rounds reuse the measured checks. The large fixed powers in this construction serve an asymptotic bound.

## Sources and formal checks

The attribution to Z. He [4] concerns only the indexed abstract on exact weighing. No proof relies on that record. For [5] the spectral input is the stated \(5\sqrt2\) bound of Theorem 8.2. The weaker bound proved in detail in the survey does not suffice for the parameters used here.

In [6] the authors’ Lemma 3.2 states the coefficient \(2/(1-2\delta)\). The last line of the dense case in Appendix B prints the weaker \(1/(1-2\delta)\). The preceding estimate has a per-measurement term \((1/2-\delta)\log_2 n+O(\log\log n)\) and a right side \(n-o(n)\), giving the former coefficient. This is a numerical comparison for a different nonadaptive model.

The original Lean disclosure concerns local steps. A separate subsequent verification covers the two bounds of Proposition 2 for a finite family of paths with witnesses satisfying the first-divergence conditions. Extracting that family from a padded decision tree, averaging over random tapes, the asymptotics and the full recovery algorithm remain mathematical arguments in the paper.
