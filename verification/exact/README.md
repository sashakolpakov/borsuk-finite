# Exact arithmetic checks

Run the six checks from the repository root with Python 3.10 or later.
They use only the standard library. Leave assertions enabled.

```sh
cd verification/exact
python3 -B check.py
python3 -B explicit44.py --test
python3 -B smaller44.py
python3 -B sieve_lean.py --check
python3 -B pointvariety44.py
python3 -B bicliques44.py
```

These programs check arithmetic and finite examples. The analytic estimates
and the argument that forces 46 colors are in the
[real manuscript](../../manuscript/finite44.pdf). The
[Lean overview](../README.md) distinguishes the unconditional existence
proof from the conditional count. The Python checks do
not formalize the quantitative point count or enumerate a counterexample
at the stated height.

[sieve_lean.py](sieve_lean.py) compares the generated
[Lean constants](../PointCount/SieveData.lean) with [sieve44.json](sieve44.json).
From this directory, use `python3 -B sieve_lean.py --write` to regenerate them.
Lean checks the congruences on these integer literals by kernel reduction.
The independent [smaller44.py](smaller44.py) check constructs the same data
by the Chinese remainder theorem.

## Original local checks

[check.py](check.py) evaluates the real and quaternionic cap fractions
$1-177/(128\sqrt{2})<1/45$ and $5/256<1/51$. It tests the local
coordinate identities at all primes through 31 using fixed seeds for
2,200 real and 1,100 quaternionic sample pairs. It also verifies rank 30
for all 16 binary forms in the [matrix construction](../../manuscript/matrices.pdf)
at $u=2$, $t=1$.

## Rational coordinates and the height sieve

A line has height $\sqrt{Q(x)}$ for a primitive integer representative
$x\in\mathbb Z^9$, where $Q(x)=x\cdot x$. The full ball fixes the first
nonzero coordinate positive. The sieved annulus uses $N/2\le |x|\le N$
and fixes the sign by $x\cdot v\equiv1\pmod M$. It also requires
$x\equiv u\pmod 2$ and $2M\mid Q(x)$.

[explicit44.py](explicit44.py) centers the projector $xx^{\mathsf T}/Q(x)$
by subtracting $I/9$. Its 44 rational coordinates have squared norm $8/9$
and squared distance $2-2(x\cdot y)^2/(Q(x)Q(y))$. The self-test checks
that formula on sample pairs. It finds 1,425 lines in the ball of height
2 and 20,606 representatives of squared norm 72 for the toy sieve
$(H,L,N)=(3,1,9)$.

To print representatives and their images, run either command from this
directory. The default output limit is three lines and their images.

```sh
python3 -B explicit44.py --ball 2 --limit 1
python3 -B explicit44.py --toy 3 1 9 --limit 1
```

The self-test also checks the numerical inequalities in the weighted
lower bound of Section 10 of the paper.

The toy generator uses the earlier modulus $M=(H!)^{2L}$. With no
arguments the script prints the earlier symbolic parameters. The
self-test also checks numerical inequalities for those parameters.

[smaller44.py](smaller44.py) uses the current parameters
$N=10^{4\,000\,000}$ and $m=10^{16\,000\,000}$, with
$M=(\prod_{p\le 3000}p^{\lfloor\log_p(10^{11})\rfloor})^{32}$ over primes.
It recomputes all 430 local factors and compares the combined $M,u,v$
with [sieve44.json](sieve44.json). It checks numerical bounds for the
sixteen truncations, incidence estimates and sample selection. Given the
paper's estimates, the height set has a 35,732,399-digit cardinality.
That cardinality and the $m$-th root of the ordered count both start with
`727494685888868408272862`. On the toy sieve, a theta coefficient and
Möbius inversion recover the same 20,606 lines as direct generation.

## Two counting conventions

[pointvariety44.py](pointvariety44.py) compares a trace in a Boolean
quotient with direct enumeration by exact distances. Of the 8,008
six-element subsets of 16 lines, 108 contain neither an independent
triple nor a $K_{2,2}$ in the orthogonality graph. Each has $6!$
orderings, giving 77,760 valid ordered lists.

[bicliques44.py](bicliques44.py) checks small heights for the
[complete bipartite count](../../notes/bicliques44.pdf) in the full ball.
Its `count(n, norm2, a, b)` takes the vector dimension and the **squared**
height cutoff $B^2$. Both sides are ordered, all lines are distinct, and
only cross pairs must be perpendicular. At $B^2=2$ in dimension nine,
two recursions agree by rank on 86,331,531,544,158,987,878,400,000 labeled
copies of $K_{10,10}$. Dividing by $2(10!)^2$ gives 3,278,033,473,680
unlabeled copies. At $B=2$ the script checks 37,621,975,104 labeled
copies of $K_{2,2}$.
