# A large independent set contained in no projective cap

For the [balanced section and law](balanced_caps.md), there are finite
sets of projectors of affine dimension 43 and diameter $\sqrt2$ with
the following two properties simultaneously.

* Every projective cap, even with its boundary included, contains
  fewer than $1/44$ of the points.
* More than $23/1000>1/44$ of the points form a set of strictly
  smaller diameter.

In particular, replacing the bound for arbitrary independent sets by
a bound for all projective caps would give an invalid test for a
Borsuk counterexample. The example leaves open the ordinary chromatic
number of the diameter graph.

## The independent set

Use $X=(\sqrt{r/2}\,U,\sqrt{r/2}\,V,\sqrt{1-r}\,W)$ as in the
companion note. Exclude $r=0$. Scale each representative to
$(U,V,Z)$ with $\|U\|=\|V\|=1$ and $|Z|^2=w=2/r-2$. Write
$a=U_1$, $b=V_1$, $s=|a|^2$, $t=|b|^2$, $p=a\bar b$.
These last three quantities depend only on the projector.
For $\lambda=17/40$, retain a point if

$$
 F=(2+w)(s+t)-\frac{(2+w)^2}{2}-2|p-\lambda|^2>0 .
$$

The test compares the energy in two coordinates to a penalty for
their relative phase. It is valid at all radii at once.

Indeed, if two retained points were orthogonal, Cauchy–Schwarz in the
remaining coordinates would give

$$
 |\bar a a'+\bar b b'|\le
 \sqrt{(1-s)(1-s')}+\sqrt{(1-t)(1-t')}+\sqrt{ww'} .
$$

The square of the left side is
$ss'+tt'+2\operatorname{Re}(\bar p p')$ by cyclic invariance of the
real part. In squaring the right side, bound each cross term
$2\sqrt{dd'}$ by $d+d'$ for
$d=(1-s)(1-t),w(1-s),w(1-t)$ respectively, and use
$ww'\le (w^2+(w')^2)/2$. After cancellation this gives

$$
 F+F'+|p+p'-2\lambda|^2\le 0 ,
$$

contradicting positivity. The same test works with arbitrary fixed
first directions in the two quaternionic planes.

## A rational certificate for its mass

The variables $s,t$ are independent with law $\operatorname{Beta}(2,2)$
by normalization of the two independent Gaussian blocks. Condition on
$s,t$ and $r$, discarding only null endpoints. The unit quaternion
$p/\sqrt{st}$ is uniform on the three-sphere. Its real part has density
$2\sqrt{1-x^2}/\pi$ on $[-1,1]$. The test requires that part to exceed

$$
 C=\frac{(1/r-s)(1/r-t)+\lambda^2}{2\lambda\sqrt{st}}\ge0 .
$$

The survival probability
$H(c)=(2/\pi)\int_c^1\sqrt{1-x^2}\,dx$ for $0\le c\le1$, extended
by zero for $c>1$, is convex on the nonnegative axis. Its derivative
is nondecreasing and reaches zero at one. Thus on any cell of the
three radii, $\mathbb E H(C)\ge H(\mathbb E C)$ for the conditional
expectation. This gives useful lower bounds with a small subdivision.

Split each of $\sqrt s,\sqrt t,r$ into 24 equal intervals. The first
two densities are $12x^3(1-x^2)$ and the last is $72x^7(1-x)$.
Write $a_-,a_+$ for the conditional moments of orders $-1,1$ of
$\sqrt s$, $b_-,b_+$ for those of $\sqrt t$, and $h,k$ for the moments
of orders $-1,-2$ of $r$. The radii remain independent on a product
cell. All its moments here are rational, and

$$
 \mathbb E C =
 \frac{(k+\lambda^2)a_-b_-
       -h(a_-b_++a_+b_-)+a_+b_+}{2\lambda}.
$$

For $0\le c<1$, use the chord lower bound for $\sqrt{1+x}$ on $[c,1]$,
multiply by $\sqrt{1-x}$, and integrate. With $\pi<22/7$ this yields

$$
 H(c)\ge \frac7{11}(1-c)^{3/2}
       \left(\frac25\sqrt{1+c}+\frac4{15}\sqrt2\right).
$$

[The checker](balanced_independent.py) integrates the power densities
exactly, rounds each square root down to a multiple of $10^{-9}$
by an integer square root, and sums the resulting lower bounds
times the cell probabilities. The sum rounded down to billionths is
$23088492/10^9$. Run it with
`python3 -B notes/research/balanced_independent.py`.

The finite approximation in the [companion note](balanced_caps.md)
can include this test as one extra measurable event. The strict gaps
in both estimates persist. As the sample is finite and there is no
orthogonal pair in the retained subset, its diameter is strictly
less than $\sqrt2$.

The lower bound also holds for **any** angular distribution with this
same radial law, after choosing the two test directions suitably.
For every fixed $U,V$ independent uniform test directions give the same
coordinate laws as above. Integrating over the directions and over
points proves the claim by averaging.
