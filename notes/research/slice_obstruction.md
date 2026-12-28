# A barrier to fixing one quaternionic coordinate energy

**Proposition.** Let $e$ be a unit vector in $\mathbb H^5$. Give any
finite list of unit vectors nonnegative weights of sum one. Write
$c_x=|e^*x|^2$. Suppose the $c_x$ are constant, or more generally
$c_x<1$ and the ratios $t_x=c_x/(1-c_x)$ lie in an interval of length
$1/40$. There is a sublist of total weight greater than
$228307/10^7>1/44$ in which no two vectors are orthogonal.

For constant $c_x=c$, the projectors $xx^*$ have trace one and
$e^*xx^*e=c$. These constraints leave at most 43 real dimensions.
Since the squared distance of two projectors is $2-2|x^*y|^2$, the
proposition rules out proving a 45-colour lower bound on this slice
by showing that every independent set has weight below $1/44$.
The ordinary chromatic number remains open. The argument concerns
the orthogonality graph, including when a sample has no orthogonal pair.

## Independent sets

Choose coordinates with $e$ first. For $c=1$ all lines coincide.
Otherwise multiply each representative by a unit quaternion on the
right to write $x=(\sqrt{c_x},\sqrt{1-c_x}\,y)$, with $y$ unit in
$\mathbb H^4$. At zero any phase works. Put $u=\sqrt{t_x}$ and use
primes for a second point. Orthogonality becomes $y^*y'=-uu'$.

If any $t_x>1$, then every $t_x\ge39/40>31/32$. For a random uniform
unit real vector $w$ in the residual $\mathbb R^{16}$ retain points
with real projection $w\cdot y>1/8$. They cannot form an orthogonal
pair since orthogonality would give $\|y+y'\|^2=2-2uu'\le1/16$.
The squared projection has mean $1/16$ by symmetry and is at most
one. It exceeds $1/64$ with probability at least $1/21$ by comparing
the mean with $1/64$ on the complementary event. Sign symmetry gives
retention probability at least $1/42$.

Now suppose $0\le u\le1$ throughout the list. Choose a unit test
direction $w\in\mathbb H^4$. Set $a=w^*y$ and
$p=(\operatorname{Re}a,|\operatorname{Im}a|)^\top$.
Write $a',q$ for the analogous data of $y'$. For an orthogonal pair,
Cauchy–Schwarz on the components perpendicular to $w$ gives

$$
|uu'+\bar a a'|^2\le (1-|a|^2)(1-|a'|^2).
$$

Since $\operatorname{Re}(\bar a a')\ge p^\top Dq$ for
$D=\operatorname{diag}(1,-1)$, expansion gives

$$
|p|^2+|q|^2+2uu' p^\top Dq+u^2(u')^2-1\le0.
$$

Put $v=(5/4,3/4)^\top$, $\lambda=7/8$ and
$M=2vv^\top-D=\frac18\left(\begin{smallmatrix}17&15\\15&17\end{smallmatrix}\right)$.
For one parameter $s\in(0,1]$ common to the list, retain a point when

$$
F_s(u,p)=p^\top(I-u^2 M)p+4\lambda s u\,v^\top p-2\lambda^2s^2
          -(1-u^4)/2-(u^2-s^2)^2>0.
$$

Subtracting $F_s(u,p)+F_s(u',q)$ from the preceding nonpositive
expression gives exactly

$$
\begin{aligned}
&\big(v^\top(up+u'q)-2\lambda s\big)^2
+\tfrac12(up-u'q)^\top(M-D)(up-u'q)\\
&\hspace{25mm}+\tfrac12(u^2+(u')^2-2s^2)^2\ge0.
\end{aligned}
$$

Here $M-D=\frac18(3,5)^\top(3,5)$ is positive semidefinite.
Thus the retained points are independent even at different energies.

## Orbit average

Take $w$ uniform on the real unit sphere in $\mathbb H^4$. For every
fixed $y$ the distribution of $w^*y$ is that of the first quaternionic
coordinate of a uniform unit vector, by transitivity of quaternionic
unitaries and invariance under conjugation. Normalizing sixteen independent
standard real Gaussians shows that $r^2=|a|^2$ has the beta $(2,6)$ law
from the first four and last twelve squared coordinates. Its radial tail
is $V(r)=(1-r^2)^6(1+6r^2)$, by integrating the density $42b(1-b)^5$
from $b=r^2$ to one. The independent direction is uniform on $S^3$,
whose polar angle from the real axis has density $2\sin^2\theta/\pi$.

Split at the equator. On each hemisphere use $z=\tan(\theta/2)$ with
$\theta$ now measured from the nearer pole. Thus $0\le z\le1$ and

$$
p=r(X,Y)^\top,\qquad X=\pm\frac{1-z^2}{1+z^2},\qquad Y=\frac{2z}{1+z^2}.
$$

Each sign contributes angular measure $(16/\pi)W(z)\,dz$ where
$W(z)=z^2/(1+z^2)^3$.

The integer calculation below uses twelve overlapping bands for $u$.
Their squared endpoints run from zero to one with increasing right
endpoints, and consecutive squared bands overlap by at least $1/40$.
Consequently the entire list fits in one band. Take the first whose
squared upper endpoint reaches $\max_x t_x$. If it is not the first
band, its squared lower endpoint lies below $\max_x t_x-1/40$.
Within a band, the same parameter $s$ gives every point retention
probability above the claimed bound. By linearity of expectation one
common choice of $w$ retains at least that much total weight.

## Exact probability check

Run `python3 -B notes/research/slice_obstruction.py` from the repository root.
The [checker](slice_obstruction.py) uses only Python integers. For fixed
sign and radius, the tested expression $F_s(u,r(X,Y)^\top)$ is

$$
\left(1-u^2\left(\frac{17}8+\frac{15}4XY\right)\right)r^2
+\frac{su}8(35X+21Y)r-\frac12-\frac{49}{32}s^2
+2s^2u^2-\frac{u^4}2-s^4 .
$$

Use $N=256$ equal angular intervals. Each entry in `BANDS` gives $s$
and the subdivision endpoints for $u$, all as numerators over $T=3200$.
For a subinterval of length $\Delta$ check at the four corners in $u,z$
the strict positivity of

$$
F_s(u,r(X,Y)^\top)-\tfrac12 s^2\Delta^2-(5u^2+6us)/N^2.
$$

Indeed, linear interpolation overestimates a twice differentiable
function by at most an upper bound for the second derivative times
the squared interval length divided by eight, by comparison with a
quadratic of constant second derivative. First interpolate in $z$.
Both first and second derivatives of $2\arctan z$ have absolute value
at most two. Hence $|X''|,|Y''|\le6$ and $|(XY)''|\le10$ using
$XY=\pm\frac12\sin(2\theta)$. Consequently the second derivative
in $z$ is at most $40u^2+48us$. Next interpolate in $u$, whose
second derivative is $-2p^\top Mp+4s^2-6u^2\le4s^2$. These two
steps prove positivity throughout the rectangle.

At $z=j/N$ the code multiplies by $32T^4(N^2+j^2)^2N^2$ to get
$Ar^2+Br-C$ with $C>0$. It searches for a common radial interval
$[l/Q,h/Q]$ with $Q=10^6$. Only the endpoint tests matter. For a
concave quadratic they suffice by concavity, and for a strictly convex
quadratic with negative constant term there is exactly one positive
root. The code rechecks both endpoints strictly at all four corners
and ignores empty intervals.

For the angular midpoint $m$, the cell average of $W$ is at least
$W(m)-1/(4N^2)$ by Taylor's theorem, since

$$
|W''(z)|=\frac{|2-26z^2+20z^4|}{(1+z^2)^5}\le6.
$$

The checker rounds this lower bound down to a multiple of $10^{-10}$
and takes its maximum with zero. It multiplies by
$56/(11N)$ and by the exact radial mass $V(l/Q)-V(h/Q)$. This uses
$16/\pi>56/11$, which follows from
$22/7-\pi=\int_0^1 x^4(1-x)^4/(1+x^2)\,dx>0$.
Summing the disjoint cells over both signs counts a subset of the
independent set, with boundaries of probability zero.

The smallest lower bound rounded down to billionths is
$22877339/10^9$, at $s=1584/3200$ on $[1504,1548]/3200$.
All 38 subinterval bounds strictly exceed $228307/10^7$.
