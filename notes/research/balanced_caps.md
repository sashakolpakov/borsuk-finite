# Small projective caps on a section of affine dimension 43

For a unit column $X\in\mathbb H^5$, put $P_X=XX^*$ and
$Q=\operatorname{diag}(1,1,-1,-1,0)$. Consider the section
$$
\mathcal S=\{X:X^*X=1,\ X^*QX=0\}.
$$
For each unit center $Y\in\mathbb H^5$, let
$C_Y=\{X:|Y^*X|^2>1/2\}$. By Bessel's inequality each cap contains no
orthogonal pair.

**Proposition.** Choose independent uniform unit vectors $U,V\in\mathbb H^2$
and $W\in\mathbb H$, and an independent $r$ of law
$\operatorname{Beta}(8,2)$. The vector
$$
 X=\left(\sqrt{r/2}\,U,\ \sqrt{r/2}\,V,\ \sqrt{1-r}\,W\right)
$$
lies in $\mathcal S$. Every center $Y$ satisfies
$$
 \Pr(|Y^*X|^2\ge1/2)\le\frac{29}{1280}<\frac1{44}.
$$

**Finite consequence.** There is a finite set of these projectors of
affine dimension 43 and diameter $\sqrt2$ in which every projective cap
contains less than $1/44$ of the points. The same sample can have an
[independent set](balanced_independent.md) of size greater than
$1/44$ of the sample. In fact the [weighted obstruction](balanced_universal.md)
forces such an independent set for every distribution on this section.

## Reduction to a scalar comparison

Write $a,b,c$ for the squared norms of the three blocks of $Y$.
They are nonnegative with $a+b+c=1$. Unitary changes of coordinates
within the blocks reduce $Y^*X$ in law to
$$
 \sqrt{r/2}\,(\sqrt a\,U_1+\sqrt b\,V_1)+\sqrt{(1-r)c}\,W .
$$
As vectors in $\mathbb R^8$, $U,V$ have independent uniform directions.
Let $T$ be their real inner product. The vector $\sqrt a\,U+\sqrt b\,V$
has squared norm $a+b+2\sqrt{ab}\,T$. Conditional on this inner product
its direction is uniform by simultaneous orthogonal invariance. At zero
length we may use any independent uniform direction.

For $-1\le t\le1$ put
$$
 A=\frac{(1-c)(1+t)}2,\qquad
 F_c(t)=\Pr\!\left(
      \left|\sqrt{Ar}\,Z_1+\sqrt{c(1-r)}\,W\right|^2>1/2
           \right),
$$
where $Z\in\mathbb H^2$ is a uniform unit vector independent of $W,r$.
Set $e=2\sqrt{ab}/(1-c)$ if $c<1$ and $e=0$ otherwise. Then
$0\le e\le1$ and the desired open cap probability is
$\mathbb E F_c(eT)$. We verify below that the cap boundaries have
probability zero.

There is a useful comparison variable $T_0$. Take an independent
$L\sim\operatorname{Beta}(4,4)$ and put $T_0=2L-1$.
The vector $(\sqrt{rL}\,Z,\sqrt{r(1-L)}\,Z',\sqrt{1-r}\,W)$, with an
additional independent uniform $Z'\in\mathbb H^2$, is uniform on the
unit sphere in $\mathbb H^5$. This follows by splitting a standard real
Gaussian into blocks of dimensions $8,8,4$ and normalizing. Testing
against a center with masses $(1-c,0,c)$ shows that

$$
 \mathbb E F_c(T_0)=\Pr(\operatorname{Beta}(2,8)>1/2)=5/256 .
$$

Define $G_c(t)=F_c(t)+F_c(-t)$ for $0\le t\le1$. The key estimate is

$$
             0\le G'_c(t)\le\frac9{10}t. \tag{1}
$$

We give an exact polynomial certificate for (1) below. To see why
this suffices, note that $T$ and $T_0$ are symmetric. Their squares
have laws $\operatorname{Beta}(1/2,7/2)$ and
$\operatorname{Beta}(1/2,4)$ respectively. The first law follows from
the first real coordinate on $S^7$, the second by changing variables in
the density of $L$. In particular $|T|$ stochastically dominates
$|T_0|$. For instance one may realize them as the absolute first
coordinate of the same standard Gaussian vector normalized using the
first eight and all nine coordinates, respectively. By this coupling
and (1),

$$
\begin{aligned}
 \mathbb E F_c(eT)
 &=\tfrac12\mathbb E G_c(e|T|)\\
 &\le\tfrac12\mathbb E G_c(|T|)\\
 &\le\mathbb E F_c(T_0)
     +\frac9{40}\left(\mathbb E T^2-\mathbb E T_0^2\right)\\
 &=\frac5{256}+\frac9{40}\left(\frac18-\frac19\right)
   =\frac{29}{1280}.
\end{aligned}
$$

## Evaluation of the conditional probability

Use coordinates $x=c+(1-c)t$ and $y=c-(1-c)t$ for the next calculation,
so that $A+c=(1+x)/2$, $A=(1-y)/2$, $c=(x+y)/2$.
If $x\le0$, Cauchy–Schwarz gives $F_c(t)=0$.

Write $(d)_k=d(d+1)\cdots(d+k-1)$, with $(d)_0=1$.
Relative to a uniform unit vector $B=(\sqrt r\,Z,\sqrt{1-r}\,W)$ in
$\mathbb H^3$, where $r$ would have law $\operatorname{Beta}(4,2)$,
the law in $F_c$ has density $r^4(6)_4/(4)_4$. Under the uniform law
write $g$ for squared projection onto the unit direction of
$(\sqrt A,0,\sqrt c)$. When $A+c>0$, $g\sim\operatorname{Beta}(2,4)$
and the squared inner product defining $F_c$ equals $(A+c)g$.
This also proves the asserted zero probability of equality at $1/2$,
since the change of density is absolutely continuous. If $A+c=0$
the inner product vanishes identically.

Assume $x>0$ and put $p=(1-y)/(1+x)$, $q=(x+y)/(1+x)$. Rotate the
first and last coordinates to the given direction and its orthogonal
complement. Under the uniform law, conditionally on $g$,
$$
 r\ \overset{\mathrm{law}}{=}
 \left|\sqrt{pg}\,\xi+\sqrt{q(1-g)h}\,\eta\right|^2
       +(1-g)(1-h),
$$
where $\xi,\eta$ are independent uniform unit quaternions and
$h\sim\operatorname{Beta}(2,2)$ is independent of them. Indeed the
remaining two quaternionic coordinates, after normalizing, are uniform
on $S^7$, with fraction $h$ of their mass in the rotated coordinate.

For nonnegative $\alpha,\beta$, independent uniform phases give
$$
 \mathbb E|\sqrt\alpha\,\xi+\sqrt\beta\,\eta|^{2d}
   =\sum_{i+l=d}\binom di
       \frac{(2)_d}{(2)_i(2)_l}\,\alpha^i\beta^l .
$$
To check this, expand the $2d$-th moment of the real part and divide
by $(2d)!/(4^d d!(2)_d)$, the moment of one real coordinate on $S^3$.
This division is valid by rotational invariance of the sum, and the
mixed odd terms vanish by symmetry.

Expanding $r^4$ and using
$\mathbb E[h^l(1-h)^{4-i-l}]=(2)_l(2)_{4-i-l}/(4)_{4-i}$ gives

$$
 \mathbb E[r^4\mid g]=
 \sum_{i+l\le4} m_{il}p^i q^l g^i(1-g)^{4-i},
 \qquad
 m_{il}=\binom4i\binom{4-i}l
        \frac{(i+2)_l(2)_{4-i-l}}{(4)_{4-i}}.
$$

The density of $g$ is $20g(1-g)^3$ and its lower threshold is
$1/(1+x)$. Substituting $g=(1+xv)/(1+x)$ gives

$$
 20\int_{1/(1+x)}^1 g^{1+i}(1-g)^{7-i}\,dg
   =\sum_{j=0}^{i+1} b_{ij}\frac{x^{8-i+j}}{(1+x)^9},
 \qquad
 b_{ij}=20\binom{i+1}j\frac{j!(7-i)!}{(8-i+j)!}.
$$

Consequently for $x>0$ we have $F_c(t)=P(x,y)/(35(1+x)^{13})$,
where the integer polynomial $P$ is

$$
 P(x,y)=35\frac{(6)_4}{(4)_4}
 \sum_{\substack{i,l\ge0\\ i+l\le4}}\ \sum_{j=0}^{i+1}
 m_{il} b_{ij}(1-y)^i(x+y)^l x^{8-i+j}(1+x)^{4-i-l}.
$$

Every term has a factor $x^4$, so the zero extension for $x\le0$
is continuously differentiable across $x=0$.

## Polynomial certificate for (1)

For $t\in[0,1]$ the variables satisfy $0\le x\le1$ and $-x\le y\le x$.
Define
$$
 R(x,y)=(1+x)(P_x-P_y)-13P.
$$
For $y\ge0$ use
$$
 N=R(x,y)(1+y)^{14}-R(y,x)(1+x)^{14},\qquad
 D=35(1+x)^{14}(1+y)^{14}.
$$
For $y\le0$ use $N=R(x,y)$ and $D=35(1+x)^{14}$.
Both formulas give $G'_c(t)=(1-c)N/D$. Since
$1-c=(2-x-y)/2$ and $x-y=2(1-c)t$, it suffices to check

$$
 N\ge0,\qquad 9(x-y)D-5(2-x-y)^2 N\ge0.
$$

The case $c=1$ is constant and immediate. In each of the other cases
substitute $y=\pm xv$ using the corresponding sign. Each polynomial
to check is now a polynomial $H(x,v)$ on the unit square. Write
$H(x,v)=\sum h_{ij}x^iv^j$. Its bidegree is at most $(32,20)$.
For $0\le a\le32$ and $0\le b\le20$ check the integers

$$
 \sum_{i\le a,\ j\le b}
       h_{ij}\binom{32-i}{a-i}\binom{20-j}{b-j}\ \ge0 .
$$

These are the coefficients of
$(1+s)^{32}(1+u)^{20}H(s/(1+s),u/(1+u))$. Their nonnegativity proves
$H\ge0$ by taking $s,u\ge0$ and extending to the closed square by
continuity. The [exact checker](balanced_caps.py) verifies all four
lists of 693 integers and checks the final numerical bound. Run
`python3 notes/research/balanced_caps.py` from the repository root.

## Finite samples and dimension

The Hermitian matrices have real dimension $5+4\binom52=45$.
The two independent affine conditions on $P_X$ are trace one and
$\operatorname{Re}\operatorname{tr}(QP_X)=0$. They account for the
whole dimension loss. Indeed, if $X^*HX$ is constant on $\mathcal S$
for a Hermitian $H$, changing signs of the three blocks independently
forces the cross terms to vanish for every choice of $U,V,W$.
Thus all off-diagonal blocks vanish. Varying $U,V$ separately forces
each diagonal block to be scalar, by the Hermitian spectral theorem.
Varying $r$ then forces the last scalar to equal the average of the
other two. Hence $H$ belongs to the span of $I,Q$, proving affine
dimension 43.

For each center $Y$ one can lower the threshold $1/2$ slightly while
keeping the cap probability below $1/44$, by continuity of measure
from above. This larger cap contains the original caps for every
center in a neighborhood of $Y$, since the change of squared inner
product is at most twice the change of unit center in Euclidean norm.
Compactness gives finitely many such enlarged caps covering the family
in this sense.

Partition the projectors by membership in these finitely many enlarged
caps. Approximate the positive cell masses by rational numbers with a
common denominator and sum one, keeping each enlarged cap mass strictly
below $1/44$. The law on projectors has no atoms since $r$ has a
density and is determined by the projector. Choose distinct projectors
in the positive cells realizing the rational proportions. The sample
size can be made arbitrarily large while preserving a fixed positive
margin in these finitely many inequalities.

Finally include a fixed affinely independent list of 44 projectors and
a fixed orthogonal pair from the section, avoiding these finitely many
points in the earlier choices. For example the fifth coordinate vector
and $(e_1+e_3)/\sqrt2$ give such a pair. With a sufficiently large
sample the strict bounds persist. The formula
$\|P_X-P_{X'}\|_F^2=2-2|X^*X'|^2$ gives diameter $\sqrt2$.

One can simultaneously approximate the probabilities of any fixed
finite list of measurable events in $X$ to arbitrary accuracy. Use the
common refinement of the cap partition on $\mathcal S$ and the events
before choosing rational proportions. The same absence of atoms in
the projected law permits distinct projectors to be selected, even
for events depending on the representative. In particular, if an
independent event has probability strictly above $1/44$, the sample
can retain this strict inequality while all cap fractions stay below
$1/44$.
