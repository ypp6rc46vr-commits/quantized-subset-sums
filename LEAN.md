# Verification scope

The [audit entry point](lean/Audit.lean) lists 30 declarations across four modules. Their [types and axiom dependencies](audit.log) and the [build log](build.log) come from a clean build of the extracted archive with cached external dependencies. The dependencies reported for these declarations are subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Checks described in the preprint

Six of the eight checks in [Quant121](lean/Check119/Quant121.lean) apply to the manuscript:

- `variance` and `countDist`: a finite variance identity and a scalar bound used in the posterior-mean argument.
- `threshold`: legality of the offset and the remainder comparison.
- `noise`, `start` and `contraction`: scalar bounds on rounding errors and on the initial and subsequent error sets, given the indicated energy, incidence and mixing assumptions.

The other two checks, `findOnes` and `remove`, concern separate applications.

## Subsequent checks for Proposition 2

The additional 22 checks use one finite family of paths. Each path comes with a witness in the prescribed ball. Each pair agrees on its query data through the first position where its answers differ. The query norms and bin widths satisfy the bounds in the statement.

- [Bins126](lean/Check119/Bins126.lean) checks the pathwise projection budget and a counting bound.
- [BinEntropy126](lean/Check119/BinEntropy126.lean) proves the Gaussian bound by integration.
- [BinTree126](lean/Check119/BinTree126.lean) combines the two transcript bounds and the entropy relaxation in `BinTree126.both`.

Padding a decision tree and extracting witnesses, averaging over random choices, the spectral input, the moment decoder, the recovery algorithm and its asymptotic cost remain paper arguments. The [scope notes](papers/adjustable-offsets/SCOPE.md) identify the external spectral estimate used. See [reproduction](README.md#reproduction) for the build commands.
