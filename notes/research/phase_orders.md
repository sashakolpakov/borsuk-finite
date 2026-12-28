# Seven phases at every root-of-unity order

For $N\ge2$ put $\zeta=e^{2\pi i/N}$. Take all the projectors $xx^*$
for
$$
 x=7^{-1/2}(\zeta^{a_1},\ldots,\zeta^{a_7}),\qquad
 a\in(\mathbb Z/N)^7 .
$$
Adding a constant to all seven exponents gives the same projector and
accounts for all repetitions. Write $G_N$ for the diameter graph of
these $N^6$ projectors in the real Euclidean space of Hermitian
matrices with the Frobenius norm. Its edges occur at the **minimum**
absolute inner product, which can be positive.

**Theorem.** For every $N$ and every probability distribution on the
vertices of $G_N$, there is an independent set of mass greater than
$1/43$. For $N=2$ one can replace $1/43$ by $1/22$. The affine dimension
is 42 for $N>2$ and 21 for $N=2$. Thus no weighting of any of these full
sets proves a counterexample by the independence ratio. The dimension
count follows by character orthogonality. The off-diagonal functions
$\zeta^{a_i-a_j}$ are distinct nonconstant characters for $N>2$,
with the reverse orientation giving the complex conjugate. For $N=2$
the two orientations coincide. The diagonal is fixed.

We also obtain **ordinary colorings** in the following cases.

* Every order in the finite table below has a coloring with at most
  42 colors, including 16 colors for the binary set.
* If the inner product minimum is zero and $6\nmid N$, there is a
  37-coloring. If in addition $10\nmid N$, seven colors suffice.
* If the minimum is zero, $N\equiv 2\bmod4$, $5\nmid N$ and $7\nmid N$,
  there is a 32-coloring.
* If the minimum is zero, $5\nmid N$, $7\nmid N$ and $3$ divides
  $N$ exactly once, 27 colors suffice. A similar test at five gives
  25 colors if $5$ divides $N$ exactly once and $6\nmid N$, $7\nmid N$.

The infinite-family colorings are proved in [the tower argument](phase_zero.md).
All these conclusions still apply to a subset whose diameter agrees
with the full set, using the original numerical thresholds. A subset
can have a different diameter or smaller affine dimension.

## From an infinite family to fifteen orders

The [continuous cap bound](phase7.md) works if the minimum absolute
inner product is at most $93/100000$. It needs only **one** pair
meeting that upper bound, regardless of how the vertices are weighted.

For $N\ge1200$, if $7\mid N$ take the seven seventh roots. Otherwise
choose $0<e<N$ with $7e\equiv1\bmod N$. Use the all-ones word and
the geometric progression with exponents $0,e,\ldots,6e$. Their
normalized overlap is
$$
 \frac{\sin(\pi/N)}{7\sin(\pi e/N)}
 < \frac{22/7}{7\cdot1200\cdot0.42}<0.00093 .
$$
Indeed $\min(e/N,1-e/N)\ge(1-1/N)/7$, and the denominator sine
exceeds $0.42$ by $\sin t\ge t-t^3/6$ at $t=3.14(1199/1200)/7$.

For smaller orders the [integer checker](phase_orders.py) tries words
$(0,\pm i,\pm j,\pm k)$, whose sums are real. It certifies a suitable
word for every remaining order outside the table. The search procedure
can miss a word without affecting correctness. Only a certified upper
bound is used to remove an order.

## The finite table

An exponent difference $w$ has squared unnormalized sum
$$
 D(w)=7+\sum_{i<j} 2\cos(2\pi(w_i-w_j)/N).
$$
For each exceptional order we enumerate all sorted words with first
entry zero whose last circular gap is at least every other circular
gap. Every word has such a representative after a permutation and
a translation modulo $N$. Both preserve $D$. The checker keeps a
superset of the minimizing words, with the bounds below. Thus the
column headed “patterns” counts retained words, including possible
ties and duplicate representatives. Colorings work against **every**
permutation and translation of these patterns.

| $N$ | Patterns | Method | Colors |
|---:|---:|---|---:|
| 2 | 2 | first-fit $(2,6)$ | 16 |
| 3 | 3 | first-fit $(3,3)$ | 27 |
| 4 | 11 | Lee balls | 42 |
| 5 | 2 | first-fit $(5,3)$ | 25 |
| 8 | 2 | parity | 16 |
| 9 | 4 | first-fit $(3,6)$ | 36 |
| 11 | 3 | first-fit $(11,2)$ | 30 |
| 15 | 6 | first-fit $(3,3)$ | 27 |
| 16 | 2 | parity | 32 |
| 17 | 4 | distinct entries | 17 |
| 19 | 2 | first-fit $(19,2)$ | 27 |
| 22 | 2 | parity | 32 |
| 25 | 3 | distinct entries | 25 |
| 29 | 2 | distinct entries | 29 |
| 31 | 2 | distinct entries | 31 |

For **first-fit** $(m,k)$ with $m\mid N$, project $a$ to
$(a_2-a_1,\ldots,a_{k+1}-a_1)\bmod m$. Form the forbidden differences
by projecting all permutations of the retained words. The checker
verifies that zero is absent and that this set is symmetric. Visit
the $m^k$ tuples in lexicographic order and assign the smallest
nonnegative color unused by earlier forbidden neighbors. Pulling back
gives the stated coloring.

For **parity**, let $k$ be the largest number of entries of one parity
in any retained word. Color by the same projection with $m=2$. Equal
colors would force $k+1$ entries of the exponent difference to agree
in parity. For **distinct entries**, every retained word has seven
different entries, so $a_2-a_1\bmod N$ is a proper color.

### The fourth roots

For $N=4$ the minimum unnormalized modulus is one. The real and
imaginary parts are integers whose sum is odd, and four copies of 1
and three of $-1$ attain it. The Lee weight of a difference $w$ is
$$
 L(w)=\sum_j\min(w_j,4-w_j)=7-\operatorname{Re}\sum_j i^{w_j},
 \qquad 0\le w_j<4.
$$
For every diameter pair every choice of representatives gives
$L(w)\ge6$. For a center $c$, take the radius-two Lee balls at $c$
and $c+e_6$ in $(\mathbb Z/4)^7$, where $e_6$ increments the sixth
coordinate. Their union has diameter at most five in the Lee metric.
Its image modulo simultaneous translation is therefore independent.

The checker stores 42 centers, each encoded by its first six base-four
digits, least significant first, with seventh coordinate zero. It
generates both balls and normalizes the seventh coordinate to zero.
The union has all 4096 vertices. Assign a vertex to its first covering
center for a partition.

We obtained the centers from [Daniel Munro's binary covering code of
length 11](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/covering-code/covering-code-2-11-2-upper-44.yml).
Discard rows 9 and 17, counting from one. For each remaining word
place its bits, read from right to left, in positions
$(9,10,0,2,1,5,4,6,3,8,7)$ of an integer $u$, numbering bits from zero.
Form $c$ by exclusive-or of $u$ with the odd-position bits shifted one
place right (inverse Gray code on pairs). If bit 10 of $u$ is zero,
set bits 10 and 11 of $c$ to one. The covering check uses the resulting
centers directly and has no external data dependency.

## Integer enclosures and reproduction

The checker sets $S=10^{15}$ and verifies
$P=3141592653589793<\pi S<P+1$ by the alternating series in Machin's
identity as in [the cap calculation](phase7.md). Reduce to $0\le2i\le N$.
For $x=2iP/(NS)$, compute $S\cos x$ up to degree 24, starting at $S$
and successively multiplying unsigned terms by $x^2/((2j-1)2j)$ and
rounding down. The initial term is exact. After the first multiplication
all multipliers are less than one, so error in term $j$ is at most
$j$. Taylor's theorem through degree 25, whose last coefficient is zero,
and the Lipschitz bound for cosine give an absolute error in the
computed $2S\cos(2\pi i/N)$ of less than
$$
 2\left(1+\sum_{j=1}^{12}j+
 S(22/7)^{26}/26!\right)<500 .
$$
Thus three approximations for a symmetric word cost at most 1500
units of error. For $SD(w)$ the bound is $E=21\cdot500$. If the least
computed value is $b$, all true minimizers have computed value at most
$b+2E$. Discarding a word above that cutoff with a running minimum is
also safe since that cutoff can only decrease.

Run both checks from the repository root using Python 3.

~~~sh
python3 -B notes/research/phase7.py
python3 -B notes/research/phase_orders.py
~~~
