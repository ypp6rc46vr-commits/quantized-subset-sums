# Version archive

[Current manuscripts](README.md)

These records preserve the earlier texts and their corrections. Dates refer to Git commits. The original files remain at their existing paths.

[First commit at this path, 2026-12-19](https://github.com/ypp6rc46vr-commits/quantized-subset-sums/commit/09a064806829d2f4092b8879d697132c2bff409c) · [PDF at that commit](https://github.com/ypp6rc46vr-commits/quantized-subset-sums/blob/09a064806829d2f4092b8879d697132c2bff409c/papers/adjustable-offsets/en/main.pdf) · [Source](https://github.com/ypp6rc46vr-commits/quantized-subset-sums/blob/09a064806829d2f4092b8879d697132c2bff409c/papers/adjustable-offsets/en/main.tex) · [Changes to v05](papers/adjustable-offsets/v05/FROM_v01.diff)

## Original English version (v01)

**Correction to the introduction (p. 2, [source line 56](papers/adjustable-offsets/en/main.tex#L56)).** The bound of $36h^2$ incorrect entries applies to the integer vector obtained **after** rounding the inverse transform to the nearest integer (ties down) and clipping each entry to $[0,m]$. It does not apply to the real vector immediately after inversion. [Lemma 4 and its proof](papers/adjustable-offsets/en/main.tex#L140-L153) already include these steps. The algorithm and main theorem are unchanged.

[Archived English PDF](papers/adjustable-offsets/en/main.pdf) · [LaTeX](papers/adjustable-offsets/en/main.tex) · [Scope and references](papers/adjustable-offsets/SCOPE.md) · [Proof index](LEAN.md) · [Lean source](lean/) · [ZIP](lean-source.zip)
