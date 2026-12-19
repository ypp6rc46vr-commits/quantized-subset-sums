# Quantized counts without offsets: Exact recovery and the cost of a first batch

Jiming Zhang · Research preprint, version 3 · [English PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Reading note](en/READING_NOTE_v03.md)

Each test reports only the number of complete groups of size $h$. The tester cannot add an offset. For binary strings with at least $n/4$ ones, one random batch attains the adaptive leading term $(2+o(1))n/\log_2(n/h^2)$ as $n/h^2$ tends to infinity. Success probability is at least $2/3$ for each input, not simultaneously for all inputs.

In a different problem, each of $b$ positions accepts one or both of two choices. For $\sqrt b\le h\le\lceil b/2\rceil$, a single batch costs $\Theta(h\sqrt b)$ tests. With two batches and an integer first-batch cap $a\ge1$, the optimal total is $\Theta(b+h^{3/2}/a)$. The transfer to variable ordering restricts the probes to three templates and uses complexity assumptions for the lower bounds.

Read the [note](en/READING_NOTE_v03.md) alongside Lemmas 4 and 5. The count of nonstars in the indicated choice case is a bound before deletion. The proof analyzes given distributions; the algorithms use dyadic probabilities.

## Verification

Eight Lean modules support 38 selected declarations including auxiliary results. They check local count, filtering, mixing and sign arguments under hypotheses. They do not verify the full sampling algorithms, success probabilities or complexity reductions. Compile the standalone source three times with pdfLaTeX in `en/`.

The [Lean sources](lean/) and [ZIP](lean-source.zip) contain the same files. See the [clean build](clean-build.log), [types and axioms](audit.log) and [checksums](SHA256SUMS). With elan installed, run these commands from this directory:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Generative AI tools assisted with proofs, Lean code and drafting. Internal checks are not external peer review. The [MIT license](lean/LICENSE) covers only the original Lean code, not the manuscript or third-party dependencies.
