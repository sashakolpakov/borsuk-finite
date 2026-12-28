# Finite Borsuk constructions and their limits

The [Gaussian integer paper](../../manuscript/complex.pdf) ([source](../../manuscript/complex.tex))
proves
$$
 b_{\mathrm{fin}}(n^2-1+k)\ge 2^{n-1}+1+k
 \qquad(n\ge5,\ k\ge0).
$$
In particular it gives 65 parts in dimension 48. Our lowest dimension
of failure remains 44, where the [Lean theorem](../../verification/FiniteBorsuk/Finite52.lean)
gives 52 parts. The new complex paper and the arguments in this directory
are research drafts with separate checks. They are outside the Lean proof.

## Finite searches below dimension 44

The [pair of $E_8$ roots](e8_pair.md) gives 57,600 explicit points
of affine dimension 42. Whether they require 44 colors remains open.
A [verified independent set](e8_independent.txt) has size 1,338.
The [matching](e8_pair.py) and [extension check](e8_extension.cpp)
prove an upper bound of 1,338 for independent sets containing 59
specified vertices. See also the
[three-point relaxation](e8_moments.md).

The [finite character search](finite_scan.md) covers 6,636 trials
at dimensions 4 through 43, including 168 at dimension 30. Every
sampled example in that search admits at most $d+1$ colors.

## Which findings are upper bounds?

Join a pair when its distance is the diameter. A coloring with at most
$d+1$ colors proves that the set admits the desired Borsuk partition.
A different test assigns nonnegative weights of total mass one. If
every independent set has mass strictly less than $1/(d+1)$ for
**one** weighting, no $d+1$ colors can cover the set. Finding a heavy
independent set for **every** weighting rules out that test. In
general the ordinary coloring question can still be open.

For projectors $xx^*$ on unit vectors, the squared distance is
$2-2|x^*y|^2$. When an orthogonal pair exists, the diameter edges
are exactly the orthogonal pairs. A smaller sample can lose every
such edge and acquire a different diameter. The thresholds here
always refer to the indicated real dimension, even if a subfamily
has smaller affine span.

### Ordinary colorings in cyclotomic families

* [Prime-power cyclic orbits](cyclotomic_towers.md) admit $d+1$
  colors for rational Fourier weights in every real affine dimension
  $d>0$. The coefficient field can include the first cyclotomic
  layer. The proof counts occupied Fourier frequencies separately
  at successive valuations and colors only the digits those
  valuations require. There are further criteria for real weights.
* [Seven phases of equal magnitude](phase_zero.md) give a different
  family in dimension 42. We project away primes larger than seven
  in the orthogonality graph. A lattice of determinant 37 then
  handles the heptagon and pentagon-plus-pair relations. In particular
  this gives 37 colors when the order is not divisible by six and the minimum overlap is zero.
* [The finite colorings](phase_orders.md) include a 42-color cover
  of all 4,096 projectors over the fourth roots. For this example
  the minimum absolute inner product is $1/7$, so treating only
  orthogonality would miss every diameter edge.

### Weighted independent sets

| Family | Real dimension | What the argument gives |
|---|---:|---|
| [All seven-phase root alphabets](phase_orders.md) | 42 for order $N>2$ | Mass $>1/43$ at the actual diameter, including positive minimum overlap. The binary case has dimension 21 and a 16-coloring. |
| [Seven complex coordinates with any fixed magnitudes](phase7.md) | at most 42 | Mass $>1/43$ if the minimum absolute inner product is at most $0.00093$. The phases can be arbitrary. |
| [Some coordinates real](mixed_caps.md) | 42 and 41 | Caps of mass $>1/43$ on $\mathbb R^4\oplus\mathbb C^3$ and $>1/42$ on $\mathbb R^2\oplus\mathbb H^3$ for orthogonality. |
| [One-coordinate](slice_obstruction.md) and [two-coordinate](slice_two.md) quaternionic energies | at most 43 | Every section of the order-five projectors by a Hermitian form with two eigenvalues has an independent set of mass $>1/44$ in the orthogonality graph. Both bounds allow narrow bands. |
| [Balanced quaternionic section](balanced_universal.md) | 43 | Every weighting has an independent set of mass $>0.0227619>1/44$ in the orthogonality graph when the first two and next two coordinates have equal total squared norm. |

The balanced section illustrates why the choice of independent sets
matters. There is a finite sample on which [every projective cap](balanced_caps.md)
has proportion below $1/44$, yet [one explicit independent set](balanced_independent.md)
has proportion above $23/1000$. The [uniform argument](balanced_universal.md)
extends the obstruction to every radial law, using an
[operator calculation](balanced_operator.md) and a
[quadrature error bound](balanced_quadrature.md).

These results leave open the partition problem on general
three-eigenvalue sections, on lists with varying complex coordinate
magnitudes, and on families where several number-field embeddings
contribute simultaneously to the distance.

## Reproducing the calculations

Run these from the repository root. The first group uses only the
Python standard library. Each program raises an error if a required
inequality or finite check fails.

~~~sh
python3 -B notes/research/phase7.py
python3 -B notes/research/phase_orders.py
python3 -B notes/research/mixed_caps.py
python3 -B notes/research/slice_obstruction.py
python3 -B notes/research/slice_two.py
python3 -B notes/research/balanced_caps.py
python3 -B notes/research/balanced_independent.py
~~~

The balanced-section check uses Arb ball arithmetic through
[python-flint](https://pypi.org/project/python-flint/0.9.0/). It runs
the quadrature and spectral tail checks internally, with one thread.

~~~sh
python3 -m venv /tmp/borsuk-research
/tmp/borsuk-research/bin/python -m pip install python-flint==0.9.0
/tmp/borsuk-research/bin/python -B notes/research/balanced_universal.py
~~~

The programs check the stated numerical bounds and finite
enumerations. Each linked proof explains the analytic or combinatorial
reduction to those calculations. The Gaussian integer proof and the
cyclic-orbit theorem use no numerical computation. These investigations
and drafts were produced with OpenAI Codex.
