# An obstruction for projectors with some real coordinates

Let $\mathbb F$ be $\mathbb C$ or $\mathbb H$, of real dimension $m$.
Consider unit vectors in
$L=\mathbb R^a\oplus\mathbb F^3\subseteq\mathbb F^{a+3}$ and the
orthogonality graph, with edges given by $x^*x'=0$ over $\mathbb F$.

**Proposition.** For every probability distribution on the unit sphere
of $L$, some projective cap $\{x:|Y^*x|^2>1/2\}$, with $Y$ a unit vector
in $L$, has mass strictly greater than the bound in the table.

| $L$ | Affine dimension $d$ of the projectors | Lower bound for the cap mass |
|---|---:|---:|
| $\mathbb R^4\oplus\mathbb C^3$ | 42 | $2329602/10^8>1/43$ |
| $\mathbb R^2\oplus\mathbb H^3$ | 41 | $2466371/10^8>1/42$ |

In particular the assertion holds for any finite sample with arbitrary
nonnegative weights of sum one. No two orthogonal unit vectors can lie
in the cap, by Bessel's inequality. Thus these families cannot yield a
lower bound of $d+2$ parts by proving that every independent subfamily
has weight less than $1/(d+1)$. This leaves the ordinary chromatic
number open.

## The dimension count

The rank-one projectors $xx^*$ are Hermitian and have trace one. The
leading $a\times a$ block is real symmetric. The $3\times3$ block
contributes three diagonal coordinates and $3m$ off the diagonal. The
rectangular block contributes $3am$. The real affine dimension is
therefore at most
$$
d=\frac{a(a+1)}2+3+3m+3am-1.
$$
Equality follows from the coordinate projectors and the projectors of
$(e_i+e_j\gamma)/\sqrt 2$ with $i<j$. For $j\le a$ use $\gamma=1$.
For $j>a$ let $\gamma$ run through the standard real basis of
$\mathbb F$. Subtracting the average of the two corresponding
coordinate projectors isolates one off-diagonal coordinate at a time.

The real Frobenius distance satisfies
$\|xx^*-x'x'^*\|_F^2=2-2|x^*x'|^2$, so whenever a sample contains an
orthogonal pair its diameter graph is exactly its orthogonality graph,
up to identifying repeated projectors.

## A distribution of cap centers

Write $\sigma$ for uniform measure on the real unit sphere of $L$.
For $Y=(Y_0,Y_1)$ let $s=\|Y_0\|^2$ be the squared length of the
$\mathbb R^a$ block. Draw $Y$ with density $w(s)$ relative to $\sigma$,
where
$$
 w(s)=
 \begin{cases}
  1/10+(9/4)s & (a,m)=(4,2),\\
  28s^2       & (a,m)=(2,4).
 \end{cases}
$$
These densities integrate to one. Under $\sigma$ the variable $s$ has
the beta law with parameters $(a/2,3m/2)$, by splitting a standard real
Gaussian vector into its two blocks and normalizing. Its mean in the
first case is $2/5$ and its second moment in the second case is $1/28$.

We prove a **pointwise** bound for the probability that this random cap
contains a given $x$. Integrating over any distribution of $x$ and
applying Fubini gives the proposition.

By orthogonal and $\mathbb F$-unitary symmetry in the respective blocks,
take $x=(\sqrt{1-r}\,e_1,\sqrt r\,e_1)$ with $0\le r\le1$. Start with
$Y$ distributed according to $\sigma$. Rotate the first real coordinate
of $Y_0$ and the real part of the first coordinate of $Y_1$ so that the
new first coordinate is the real part of $x^*Y$. Let $t$ be the sum of
squares of this new first coordinate and the $m-1$ imaginary coordinates
of the first entry of $Y_1$. Write $q$ for the fraction of $t$ due to the
new first coordinate. The probability-zero case $t=0$ may be discarded.
Then
$$
 |x^*Y|^2=t\big(r+(1-r)q\big).
$$

Put $b=a+3m-m$. Under $\sigma$ the variables $t,q$ are independent,
with laws $\operatorname{Beta}(m/2,b/2)$ and
$\operatorname{Beta}(1/2,(m-1)/2)$ respectively. This follows by the
same normalized Gaussian argument. Writing $q=\cos^2\theta$,
$0\le\theta\le\pi/2$, the angle has density $1$ or $2(1-q)$ relative
to $2\,d\theta/\pi$, respectively. The densities of $t$ are
$4(1-t)^3$ and $30t(1-t)^4$.

Conditionally on $(t,q)$ the remaining $b$ coordinates have the law of
$\sqrt{1-t}\,V$ for a uniform real unit vector $V$ in dimension $b$.
Writing $P=(1-r)q$, we have, in distribution,
$$
s=\left(\sqrt{Pt}+\sqrt{r(1-t)}\,V_1\right)^2
       +(1-t)\sum_{i=2}^a V_i^2 .
$$
The sign of the first coordinate can be absorbed by symmetry of $V_1$.
The sphere moments are $\mathbb E V_i^2=1/b$,
$\mathbb E V_i^4=3/(b(b+2))$ and
$\mathbb E V_i^2V_j^2=1/(b(b+2))$ for $i\ne j$. They follow from the
beta law of one squared coordinate and $\sum V_i^2=1$. Thus
$$
\begin{aligned}
\mathbb E[s\mid t,q]&=Pt+\frac{r+a-1}{b}(1-t),\\
\mathbb E[s^2\mid t,q]&=P^2t^2+\frac{2P(3r+a-1)}{b}t(1-t)\\
&\qquad+\frac{3r^2+2(a-1)r+(a-1)(a+1)}{b(b+2)}(1-t)^2.
\end{aligned}
$$

## Exact interval certificate

The remaining calculation uses rational lower sums. Run
`python3 notes/research/mixed_caps.py` from the repository root. The
[checker](mixed_caps.py) uses the Python standard library and no
floating-point arithmetic.

Use $n=256$ for $\mathbb C$ and $n=128$ for $\mathbb H$. Divide $[0,1]$
for $r$ and $[0,\pi/2]$ for $\theta$ each into $n$ equal intervals.
On a cell write $u\le r\le v$ and let $Q,H$ bound $q,1-q$ from below.
Put $d_* = u+(1-u)Q$. If $d_*\le1/2$ use zero. Otherwise choose
$$
 p\le(1-v)Q,\qquad z\le1-\frac1{2d_*},\qquad T=1-z,
$$
rounding $p,z$ down to multiples of $2^{-32}$. Then $P\ge p$, and
$t>T$ suffices for the strict cap inequality. In the moment formulas
replace $P$ by $p$ and all remaining occurrences of $r$ by $u$.
Every term is nonnegative and these replacements give lower bounds.

Multiply by the density of $t$ and integrate from $T$ to one.
For the complex case the resulting contribution before division by $n$ is
$$
 z^4\left(\frac1{10}+\frac9{20}p(1+4T)
   +\frac9{40}(3+u)z\right).
$$
For the quaternionic case, including the angular weight, it is
$$
\begin{aligned}
2H z^5\big[&
p^2(168T^3+84T^2z+24Tz^2+3z^3)\\
&+p(1+3u)z(28T^2+8Tz+z^2)\\
&+(3u^2+2u+3)z^2(T+z/8)\big].
\end{aligned}
$$
Both formulas follow by substituting $t=T+zv'$ and integrating powers
of $v'$ and $1-v'$ on $[0,1]$.

For the angular cell with index $i$ starting at zero, write
$q=(1+\cos(2\theta))/2$. Use $333/106<\pi<355/113$, which follows for
example from $\pi/4=4\arctan(1/5)-\arctan(1/239)$ by the alternating
series through degree 13 with the next-term error. At the right endpoint
bound the cosine below by its degree-14 Maclaurin polynomial evaluated at
$355(i+1)/(113n)$. At the last endpoint use $Q=0$ directly. At the left
endpoint bound the cosine above by its degree-16 polynomial at
$333i/(106n)$. The arguments lie in $[0,\pi]$ and the omitted cosine
terms alternate with decreasing absolute values. These bounds give
$Q,H$ after rounding down to multiples of $2^{-32}$ and clipping below
at zero.

With $D=2^{32}$ the checker clears denominators by $40D^6$ or $8D^{11}$
respectively. For every radial interval it adds the $n$ angular
contributions and divides by $n$ by cross multiplication. The smallest
lower sums occur at radial indices 136 and 84, counting from zero.
They strictly exceed the two fractions in the proposition.
