# A cap obstruction for seven complex coordinates of fixed moduli

Fix $q_i\ge0$, $\sum_{i=1}^7q_i=1$. Take unit vectors $x\in\mathbb C^7$
with $|x_i|^2=q_i$. The projectors $xx^*$ lie in a real affine space
of dimension 42 because the seven diagonal entries are fixed. With
the Frobenius norm,

$$
\|xx^*-yy^*\|^2=2(1-|\langle x,y\rangle|^2).
$$

**Claim.** For any probability distribution on a finite list of these
projectors, each row of the following table gives a unit vector $e$
for which the cap $|\langle e,x\rangle|>c$ exceeds the stated mass.
Every pair in the cap satisfies $|\langle x,y\rangle|>\delta$.

| $7c$ | $\delta$ | Strict lower bound on mass |
| ---: | ---: | ---: |
| $4.95$ | $1/9800$ | $0.02333$ |
| $4.95205$ | $0.00093$ | $0.0232559$ |

Both mass bounds exceed $1/43$. The pair assertion follows by splitting
$x,y$ into their components along $e$ and orthogonal to $e$. The reverse
triangle inequality and Cauchy–Schwarz give
$|\langle x,y\rangle|>c^2-(1-c^2)\ge\delta$.

This applies to arbitrary complex phases, including roots of unity from
any cyclotomic tower, when the projectors are evaluated in one complex
embedding. If the minimum absolute inner product is at most $0.00093$,
the second cap has strictly smaller diameter. Thus weighting the vertices
to force every independent set to have mass at most $1/43$ cannot work
in that case. This leaves the ordinary chromatic number open. The claim
gives no such conclusion for varying profiles $q$ within one list, larger
minimum overlap or a metric combining several embeddings.

## The flat profile and a simplex integral

First suppose all $q_i=1/7$. Choose $e$ of the same profile with seven
independent uniform phases. For each fixed $x$ the retention probability is

$$
p=\Pr\left(\left|\sum_{i=1}^7 e^{i\theta_i}\right|>R\right),
\qquad R=7c,
$$

where the $\theta_i$ are independent and uniform modulo $2\pi$. Hence
the expected cap mass is $p$. Write $X=\sum_i\cos\theta_i$. Rotational
invariance gives

$$
p=\mathbb E\left[{\bf1}_{X>R}\frac{2X}{\sqrt{X^2-R^2}}\right],
$$

with the integrand taken as zero for $X\le R$. Indeed, rotating a fixed
sum of modulus $a>R$ by a uniform angle gives the average

$$
\frac1\pi\int_R^a
\frac{2x\,dx}{\sqrt{(x^2-R^2)(a^2-x^2)}}=1
$$

by substituting $(x^2-R^2)/(a^2-R^2)$. The average vanishes for $a\le R$.

The variables $u_i=(1-\cos\theta_i)/2$ have independent densities
$1/(\pi\sqrt{u_i(1-u_i)})$ on $(0,1)$. Set $T=(7-R)/2$ and
$u_i=T v_i$. On $X>R$, put $v_0=1-\sum_{i=1}^7 v_i>0$, so that
$X=R+2Tv_0$. With $d=Tv_0/R$ and $D=\{Tv_i<1,\ 1\le i\le7\}$ we get

$$
p=\frac{\sqrt R\, T^3}{6\pi^3}\,
\mathbb E_\nu\left[
{\bf1}_D\frac{1+2d}{\sqrt{1+d}}\prod_{i=1}^7(1-Tv_i)^{-1/2}
\right].
$$

Here $\nu$ is the probability measure on the simplex with density
$(6/\pi^4)\prod_{i=0}^7 v_i^{-1/2}$ against $dv_1\cdots dv_7$.
For nonnegative integers $m_i$ its moments are

$$
\mathbb E_\nu\prod_{i=0}^7 v_i^{m_i}
=\frac{\prod_{i=0}^7(1/2)_{m_i}}{(4)_{\sum_i m_i}},
\qquad (a)_m=\prod_{j=0}^{m-1}(a+j).
$$

Both formulas follow by integrating $\prod t_i^{m_i-1/2}e^{-t_i}$ over
the positive orthant, first separately and then using $t_i=s v_i$ with
$s=\sum t_i$, whose Jacobian is $s^7$.

## Rational lower bound

The function $(1+2d)/\sqrt{1+d}=2\sqrt{1+d}-1/\sqrt{1+d}$ has positive
fifth derivative on $d\ge0$. Its fourth-order Taylor polynomial

$$
L(d)=\sum_{j=0}^4 a_jd^j
=1+\frac32d-\frac58d^2+\frac7{16}d^3-\frac{45}{128}d^4
$$

is therefore a lower bound and is positive on $0\le d\le T/R<1$.
Let $P$ truncate the product
$\prod_{i=1}^7(1-Tv_i)^{-1/2}$ at total degree 80 in $v_1,\ldots,v_7$.
The nonnegative Taylor coefficients make $P$ a lower bound on $D$.
We first integrate $LP$ on the whole simplex, then subtract an upper
bound for its integral over $D^c$.

Define

$$
c_k=[z^k]\left(\sum_{j=0}^{80}\frac{(1/2)_j^2}{j!}z^j\right)^7.
$$

One factor $(1/2)_j$ comes from the binomial series and the other from
the simplex moment. By the displayed moment identity,

$$
M=\mathbb E_\nu LP
=\sum_{k=0}^{80}\frac{c_k T^k}{(4)_k}
\sum_{j=0}^4 a_j \left(\frac{T}{R}\right)^j
\frac{(1/2)_j}{(4+k)_j}.
$$

On $D^c$ we have $v_0\le1-1/T$, so
$L(d)\le1+3(T-1)/(2R)<1.01$. Since
$(1/2)_j(1/2)_l\le(1/2)_{j+l}$, the multinomial formula bounds the
degree $k$ part of $P$ by $(1/2)_k(T\sum_{i=1}^7v_i)^k/k!$. Thus
$P\le B=\sum_{k=0}^{80}(1/2)_k T^k/k!$. Each $v_i$ has density
$v^{-1/2}(1-v)^{5/2}/(5\pi/16)$, by integrating out the remaining
coordinates. Consequently

$$
\nu(Tv_i\ge1)\le\frac{2\sqrt T}{7(5\pi/16)}
  (1-1/T)^{7/2}.
$$

Multiplying the right side by $7\cdot1.01 B$ gives an upper bound
$E$ on the lost integral. Therefore $p\ge C(M-E)$ with
$C=\sqrt R\,T^3/(6\pi^3)$. The following bounds give the two rows
of the claim.

| $R$ | Lower bound on $\sqrt R$ | Lower bound on $C$ | Lower bound on $M$ | Upper bound on $E$ |
| ---: | ---: | ---: | ---: | ---: |
| $4.95$ | $2.22485$ | $0.0128786$ | $1.81242$ | $0.00012$ |
| $4.95205$ | $2.22532$ | $0.01284279$ | $1.81092$ | $0.00010$ |

[The exact checker](phase7.py) verifies the table using rational
arithmetic. It checks $3<\pi<355/113$ by
alternating series in $\pi=16\arctan(1/5)-4\arctan(1/239)$, which
follows from $\tan(4\arctan(1/5))=120/119$ by subtracting $\pi/4$.

## Averaging two lengths

For independent uniform phases $\theta_i$ write
$W(q)=\sum_i q_i e^{i\theta_i}$. We compare the tail
$\Pr(|W(q)|>c)$ before and after replacing the largest and smallest
weights $a,b$ by their average. Let $Y$ be the sum of the remaining
steps, of total length $U=1-a-b$. It is enough to show that

$$
              t\longmapsto \Pr(|Y+t|\le c)
              \quad\hbox{is nonincreasing for }t\ge0. \tag{1}
$$

Indeed the sum of the two chosen steps has squared modulus
$(a+b)^2-2ab(1-\cos\phi)$, where $\phi$ is their phase difference.
This decreases weakly under averaging. By independence and rotational
invariance the probability of the disk conditional on those steps is
given by (1) at their resultant length. Thus averaging can only lower the
tail probability. If $U\le c$, (1) is immediate since for every $|y|\le c$
the set of $t\ge0$ with $|y+t|\le c$ is an interval starting at zero.

Suppose now the remaining five lengths $s_i$ are positive, with
$m=\min s_i$, and $U-m<c<U$. In our application $c>1/2$, so
$r_0=2c-U>0$. We prove that on $r_0<|y|<U$ the law of $Y$ has a planar
density $g(|y|)$ decreasing in the radius.

Let $f$ be the density of $\operatorname{Re}Y$. For $0<w<2m$ the
density $f(U-w)$ is the convolution at $w$ of the five densities
$1/(\pi\sqrt{z(2s_i-z)})$ on $(0,2s_i)$. Scaling $z_i=w t_i$ in the
convolution with $\sum t_i=1$ gives $w^{3/2}$ times a power series in
$w$ with nonnegative coefficients. Indeed each $(2s_i-wt_i)^{-1/2}$
has such a series, converging uniformly on compact subintervals of
$[0,2m)$, and the remaining factor $\prod t_i^{-1/2}$ is integrable.
Hence $f$ is decreasing and convex on $(U-2m,U)$, which contains
$(r_0,U)$, and tends to zero at $U$.

For $r_0<r<U$ the same rotation integral as above gives, after integration
by parts,

$$
\begin{aligned}
\Pr(|Y|>r)
 &= -2\int_r^U \sqrt{x^2-r^2}\, f'(x)\,dx
  =\int_r^U 2\pi s\,g(s)\,ds,\\
g(s)&=\frac1\pi\int_s^U\frac{-f'(x)}{\sqrt{x^2-s^2}}\,dx .
\end{aligned}
$$

The last equality follows by interchanging the nonnegative integrals.
Rotational invariance gives the asserted planar density. Substituting
$x=s+h$ shows that $g$ is nonincreasing since $-f'$ is nonnegative and
nonincreasing and $\sqrt{h(2s+h)}$ increases with $s$.

The event $|Y|=U$ has probability zero since all five phases would
have to agree. Extend this outer density by zero for $r\le r_0$ and $r\ge U$. The
remaining measure is supported on $|y|\le r_0<c$, where (1) holds
pointwise. For the outer density, at a fixed height $v$ with $|v|<c$
put $h=\sqrt{c^2-v^2}$. The disk cuts out the interval
$[-h-t,h-t]$. As $t$ increases the change in its integral from $t_1$ to
$t_2$ is

$$
\int_{t_1}^{t_2}(g(r_f)-g(r_n))\,dt,\qquad
r_f=\sqrt{(h+t)^2+v^2},\quad r_n=\sqrt{(h-t)^2+v^2}.
$$

Here $r_f\ge r_n$ and $r_f+r_n\ge2c$ by the triangle inequality.
Whenever $r_f<U$, we therefore have $r_n>r_0$ and the integrand is
nonpositive. For $r_f\ge U$ this is true by definition. Integrating in
$v$ proves (1).

## Arbitrary fixed profile

Order the weights $q_1\ge\cdots\ge q_7$. Every choice of random center
below uses independent uniform phases, so the retention probability is
the same for every point of the given profile.

If $q_6+q_7\ge1/8$, use centers of profile $q$. The absolute inner product
has law $|W(q)|$. We have

$$
q_1+q_6+q_7\ge(1-q_6-q_7)/5+q_6+q_7\ge3/10.
$$

This gives $U-m\le7/10<c$ for the remaining five lengths, all positive.
Thus (1) applies. Averaging the largest and smallest cannot decrease
the sum of the two smallest weights, since the new weights are the
average of two permutations of the old ones and this sum is the minimum
of all pair sums. Repeat the averaging after reordering. The sum of
squares drops by $(a-b)^2/2$ each time, so the range tends to zero and
the weights tend to $1/7$. The tail at the limit is bounded above by
the initial tail, by Fatou's lemma for the open event $|W|>c$.
The flat profile bound therefore applies.

If $q_6+q_7<1/8$, put $A=\sum_{i=1}^5 q_i>7/8$. Use centers supported
on the first five coordinates with squared moduli $p_i=q_i/A$. The
absolute inner product has law $\sqrt A\,|W(p)|$. It suffices that
$|W(p)|>19/25$ since $c/\sqrt A<19/25$ for both rows. For five weights
the largest and smallest sum to at least $1/4$ since $4a+b\ge1$.
Thus $U\le3/4<19/25$ at every averaging step, and the same argument
reduces to five equal weights at threshold $19/25$.

For five equal weights the simplex calculation has $R=19/5$, $T=3/5$.
There are six simplex coordinates, giving normalizing integral
$\pi^3/2$ and power $T^2$. Since $T<1$, the region $D$ is the entire
simplex, and the integrand inside the expectation is at least one.
The resulting tail is at least $\sqrt R\,T^2/(2\pi^2)>0.034$.
In each case a center attaining the required cap mass exists by
averaging over the chosen centers.
