# Quantized counts without offsets
**Exact recovery and the cost of a first batch**

Jiming Zhang · Reading note for the English edition, v03

**Correction tables (Lemmas 4–5, pp. 5–7).** Each of at most $N+1$ guesses specifies a mean, an inclusion probability $p$ and a threshold $A$ that is a positive multiple of $h$. Guesses with the same $p$ share a table. Every table must satisfy $Np\ge c_0\sqrt N$. Only the correct guess needs (7). For $p>4/5$, the lower bound $3N/5$ on nonstars holds **before deletion**. At least $3N/5-N/32-1$ remain, enough to retain $\lfloor N/16\rfloor$ for large $N$.

**Sampling (pp. 7–10).** Take the first $s$ positions of a uniform permutation for the reference sample. Independently permute the sample and marker for each mixed row. Sorting independent uniform keys gives each permutation uniformly conditional on no tie. A tie within any sort counts as failure. Return a fixed binary word without retrying.

In the second batch every candidate $M'\in[b/2,b]$ satisfies $h/b\le\min(1,h/M')\le2h/b$. Rounding by at most one grid step gives $h-\sqrt h\le bp\le2h+\sqrt h$. Thus all candidates meet the size condition since $h\ge\sqrt b$. The algorithms sample their dyadic probabilities exactly.

**Two rings (Proposition 8, pp. 11–12).** Each formula is a conjunction of three-literal clauses, with repetitions allowed. Identical ordinary coordinates imply $\Delta(A-X_i)=\Delta(B-X_j)=0$ across the two sign assignments. The offsets may differ from each other. One satisfying Boolean assignment gives two local sign choices per copy. Varying these over $L$ copies gives $2^L$ system points with the other ring and coupling signs fixed, even for a uniquely satisfiable formula.

**Proof tools.** Posterior means prove the transcript bound in Lemma 3. Theorem 9 uses the resulting success bound without computing those means. Bshouty [1] supplies Fourier elimination in Theorem 3 and the even-parity selection in Section 2.3 and the proof of Theorem 4. The binary blocking appears in [11], Lemma 3. Damaschke [6], Section 3, supplies the critical pool idea. Page 9 derives the prefix schedules, deletion and addition tests, and batch counts.
