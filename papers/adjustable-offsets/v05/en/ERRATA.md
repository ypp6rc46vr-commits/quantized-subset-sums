# Correction to “Exact recovery from quantized subset sums with adjustable offsets”

Jiming Zhang

## The inverse transform and integer rounding

**The published English preprint v01 is affected.** The same omission occurs in English v02 and v03 and in Chinese v01–v03. In the introduction, in the paragraph explaining the scale of the construction (source line 56), the bound on the number of wrong entries applies to the final integer vector.

For each detecting row, the inverse transform gives a real vector with total squared error at most 9h². Round each coordinate to a nearest integer, taking the smaller integer at a tie, then clip to the interval from zero to the group size. Each wrong output coordinate requires at least 1/4 of squared error. Thus at most 36h² integer entries are wrong.

For example, take h = 3, H = 512 and a count of one in every group for the selected row. The first pool has count 512 and each other pool has count 256. Rounding these down to multiples of three gives 510 and 255. After forming the signed measurements, only the first entry is nonzero, with value 510. Inversion gives 510/512 in every coordinate. All 512 real entries differ from one, though 36h² = 324. Their total squared error is 1/128, and nearest-integer rounding recovers every entry.

Version v04 corrects the introduction in both languages. The proof of Lemma 4 already included the rounding and clipping steps. Its bound (5), the algorithm and the main theorem are unchanged.

## The prediction increment in the alternative proof of Proposition 2

In English and Chinese v04 only, the explanation in Section 2 (line 118) divided by the bin width twice. The feature in line 94 is already \(a_i/b_i\). Given the previous replies, the offset cancels in the difference of predictions. The absolute change is bounded by
\[
\|a_i/b_i\|\,\|M_i-M_{i-1}\|\le (A/h)\|M_i-M_{i-1}\|.
\]
For example, take equally likely witnesses −1 and 1, coefficient and offset 1 and bin width 2. The prediction moves from 1/2 to 0 or 1, a change of 1/2 in absolute value. A second division would give the false bound 1/4. Version v05 corrects this sentence. The conditional standard deviation bound, the projection proof and the theorem are unchanged.
