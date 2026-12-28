# A barrier for the quaternionic 2+3 split

**Proposition.** Let $E$ be a quaternionic two-plane in $\mathbb H^5$.
Give any finite list of unit vectors nonnegative weights of sum one.
Suppose $c_x=\|\operatorname{proj}_E x\|^2$ is constant, or more
generally $c_x<1$ and the ratios $t_x=c_x/(1-c_x)$ lie in an interval
of length $1/80$. Some sublist of total weight greater than
$1139/50000>1/44$ contains no orthogonal pair.

Together with the [one-coordinate case](slice_obstruction.md), this
covers **every** section $x^*Hx=c$ with $H$ quaternionic Hermitian
having exactly two distinct eigenvalues. Indeed its smaller eigenspace
by dimension has quaternionic dimension one or two. If its eigenvalue
is $\lambda$ and the other is $\mu$, the equation fixes the squared
projection length to $(c-\mu)/(\lambda-\mu)$. The obstruction concerns
a weighted independence bound for the orthogonality graph. It does
not yield an ordinary 44-colouring.

## Choice of coordinates and outer ranges

Write $x=(\sqrt{c_x}\,y,\sqrt{1-c_x}\,v)$ with unit $y\in\mathbb H^2$
and $v\in\mathbb H^3$, taking arbitrary unit vectors in unused blocks.
Choose independent uniform unit test directions in the two blocks,
common to the whole list. Call their quaternionic coordinates $y_1,v_1$.
Since two orthogonal unit vectors cannot both have squared projection
onto one line greater than $1/2$, the following tests give independent
sublists.

* If the whole list has $t_x\ge5/4$, or $c_x=1$ throughout, then
  $c_x\ge5/9$. Retain points with $|y_1|^2>9/10$. By the beta $(2,2)$
  law the probability is $7/250$.
* If the whole list has $t_x\le11/25$, then $1-c_x\ge25/36$.
  Retain points with $|v_1|^2>18/25$. By the beta $(2,4)$ law the
  probability is $(7/25)^4(1+72/25)>1139/50000$.

For the remaining lists write $u=\sqrt{t_x}$. Choose a single band
$[l,h]$ for all $u$ from the sixteen specified by `BANDS` in the
[checker](slice_two.py). Their endpoints are numerators over $T=400$.
In the $t_x$ variable the interval endpoints are squared. The checker
verifies that the resulting intervals, including the two outer ranges,
have increasing right endpoints and successive overlaps of length at
least $1/80$. Thus the first interval whose right endpoint reaches
$\max_x t_x$ covers the whole list. Put $s=(l+h)/2$.

## The common test for a central band

Choose a common right phase for the two blocks of each representative
so that $y_1=a\ge0$, using phase one if $y_1=0$. Set
$p=(\operatorname{Re}v_1,|\operatorname{Im}v_1|)^\top$.
Use primed letters and $q$ for the second point. Orthogonality implies

$$
|uu' aa'+\bar v_1 v'_1|\le
 uu'\sqrt{(1-a^2)(1-(a')^2)}+\sqrt{(1-|p|^2)(1-|q|^2)} .
$$

This follows by Cauchy–Schwarz separately in the two remaining blocks.
Square both sides. Bound the cross term on the right from above by
$u^2(1-a^2)(1-|p|^2)+(u')^2(1-(a')^2)(1-|q|^2)$.
With $D=\operatorname{diag}(1,-1)$, use
$\operatorname{Re}(\bar v_1v'_1)\ge p^\top Dq$. Define

$$
G_b(u,a,p)=(1+u^2(1-a^2))|p|^2-u^2(1-a^2)-1/2+u^2 b^2(a^2-1/2).
$$

The squared inequality gives

$$
G_{u'}(u,a,p)+G_u(u',a',q)+2uu' aa'p^\top Dq\le0.
$$

Set $G=\min(G_l,G_h)$, so $G\le G_b$ throughout the band.
Put $V=(13/12,5/12)^\top$, $\lambda=3/5$ and
$M=2VV^\top-D=\frac1{72}\left(\begin{smallmatrix}97&65\\65&97\end{smallmatrix}\right)$.
Retain a point if

$$
F(u,a,p)=G(u,a,p)-u^2a^2p^\top Mp+4\lambda s u aV^\top p-2\lambda^2s^2>0.
$$

After replacing both $G$ terms in the inequality by their minima,
subtract the sum of the two tests. The difference is

$$
(V^\top(uap+u'a'q)-2\lambda s)^2+
\tfrac12(uap-u'a'q)^\top(M-D)(uap-u'a'q)\ge0,
$$

since $M-D=\frac1{72}(5,13)^\top(5,13)$. This proves independence
even at distinct energies.

## Distribution and exact check

For each fixed $x$, the two independent test directions give independent
coordinates distributed as the first quaternionic coordinate on their
respective spheres. Multiplying the second coordinate by the phase
determined by the first preserves this independence by rotation
invariance. As in the [one-coordinate proof](slice_obstruction.md),
normalizing independent real Gaussians gives $a^2$ the beta $(2,2)$
law and $r^2=|p|^2$ the independent beta $(2,4)$ law. Thus the first
cumulative probability is $3a^4-2a^6$ and the second radial tail is
$(1-r^2)^4(1+4r^2)$. For the lower bound count only the hemisphere
$\operatorname{Re}v_1\ge0$, parameterized by $p=r(X,Y)^\top$ with

$$
X=(1-z^2)/(1+z^2),\qquad Y=2z/(1+z^2),\qquad 0\le z\le1.
$$

Its unnormalized angular measure is $(16/\pi)W(z)\,dz$ with
$W(z)=z^2/(1+z^2)^3$. The checker bounds this on an interval of length
$1/n$ and midpoint $m$ by using $16/\pi>56/11$ and average weight at
least $\max(0,W(m)-1/(4n^2))$, rounded down to a multiple of $10^{-10}$.
This follows from $|W''|\le6$ as in the one-coordinate proof.

Run `python3 -B notes/research/slice_two.py` from the repository root.
The checker uses integer arithmetic. In each $u$ band, of length
$\Delta=h-l$, subdivide $a,z\in[0,1]$ into $n$ equal intervals each.
For fixed $r$, test the following quadratic at the eight corners of
each box in $(u,z,a)$.

$$
F(u,a,r(X,Y)^\top)-\frac{\Delta^2}4
  -\frac{5u^2/2+3su}{n^2}-\frac{u^2(h^2+1)}{4n^2}.
$$

Positivity of the eight tests suffices. This assertion can be checked
separately for each of the two smooth functions $F_b$ defined using
$G_b$ in place of $G$, for $b=l,h$. Positivity at each corner for
the minimum guarantees it for both functions. Interpolate first in $z$,
then in $a$, then in $u$. The overestimate by linear interpolation is
bounded by an upper bound on the second derivative times the squared
interval length divided by eight. Explicitly,

* $\partial_{zz}F_b\le20u^2+24su$ since $|X''|,|Y''|\le6$,
  $|(XY)''|\le10$, $(130/72)\cdot10<20$ and
  $4\lambda(18/12)\cdot6<24$.
* $\partial_{aa}F_b=2u^2(b^2+1-|p|^2-p^\top Mp)\le2u^2(h^2+1)$
  since $M$ is positive definite.
* $\partial_{uu}F_b=2((1-a^2)(|p|^2-1)+b^2(a^2-1/2)-a^2p^\top Mp)
  \le h^2\le2$.

At $z=j/n$ the checker multiplies the corner expression by
$1800T^4(n^2+j^2)^2 n^2$. For each resulting $Ar^2+Br-C$, integer
square roots propose radial endpoints of denominator $10^6$. In every
counted cell the code rechecks $C>0$ and strict positivity at both
endpoints of a common interval for all eight quadratics. This guarantees
positivity between those endpoints by concavity if $A\le0$, and by
uniqueness of a positive root if $A>0$. The method for proposing
endpoints need not find the largest interval.

The probability lower bound sums the product of the three interval
probabilities over all counted cells. Boundaries have probability zero.
The minimum rounded down to billionths is $22830544/10^9$ on the
$u$ band $[296,306]/400$, above the stated threshold. By linearity of
expectation some common pair of directions retains more than
$1139/50000$ of the total weight.
