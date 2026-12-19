# Quantized subset sums and counts

Jiming Zhang · Research preprints, not peer reviewed

## Quantized counts without offsets: Exact recovery and the cost of a first batch

[English PDF](papers/without-offsets/en/main.pdf) · [LaTeX](papers/without-offsets/en/main.tex) · [Reading note](papers/without-offsets/en/READING_NOTE_v03.md) · [Proof scope](papers/without-offsets/) · [Lean ZIP](papers/without-offsets/lean-source.zip)

Without an adjustable offset, a single random batch recovers dense binary strings at the adaptive leading cost in the fine-bin regime. A separate two-choice problem quantifies how the size of the first batch changes the total number of tests.

## Exact recovery from quantized subset sums with adjustable offsets

**Current version (v05)** · [English PDF](papers/adjustable-offsets/v05/en/main.pdf) · [LaTeX](papers/adjustable-offsets/v05/en/main.tex) · [中文译稿](papers/adjustable-offsets/v05/zh/main.pdf) · [中文源码](papers/adjustable-offsets/v05/zh/main.tex)

[Errata](papers/adjustable-offsets/v05/en/ERRATA.md) · [勘误](papers/adjustable-offsets/v05/zh/ERRATA.md) · [Version archive](ARCHIVE.md) · [Proof index](LEAN.md)

Version 5 states explicitly where the integer rounding is used and counts the bin width only once in the normalized prediction estimate. The construction and main theorem are unchanged. The adjustable-offset proof checks below cover the same selected steps, not the entire paper.

### Problem

Suppose a counter only reports complete batches of five. A subset containing ten ones and a subset containing fourteen ones both return two. Adding one before division separates them: the replies become two and three. How many such measurements suffice to recover every bit of an unknown binary string?

For a string of length $n$ and a known positive integer $h$, each query selects a subset $S$ and an integer offset $0\le c<h$. The reply is

$$
\left\lfloor\frac{\sum_{i\in S} x_i+c}{h}\right\rfloor.
$$

### Results

Write $D=n/h^2$. The paper gives the following bounds on the minimum worst-case number of queries for deterministic exact recovery:

| Regime | Queries |
| --- | --- |
| $D\to\infty$, however slowly | $(2+o(1))n/\log_2 D$ |
| $D$ bounded | $\Theta(n)$ |
| $D\to 0$ | $(1+o(1))n$ |

One algorithm attains the upper bounds in time polynomial in $n$ and the bit length of $h$. The subsets can be prepared in advance, but the offsets can depend on earlier replies. The construction is asymptotic. It does not establish practical efficiency or a leading constant for every positive finite limit of $D$.

The lower bounds also apply to randomized strategies with a worst-case query cap and success probability bounded away from zero on uniformly distributed inputs.

## Reproduction for the adjustable-offset paper

Compile the standalone sources three times each in their directories, using pdfLaTeX for English and XeLaTeX for Chinese. With elan installed, run the following from the repository root:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [Lean checks](LEAN.md) cover selected results only. The [archive](lean-source.zip) contains the tracked Lean tree. SHA-256: `a029a1949e8b65460031267a33ea8c3405e913df5472d0b451827730afdd00f7`.

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. Internal AI-assisted checks are not external peer review. The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or third-party dependencies.
