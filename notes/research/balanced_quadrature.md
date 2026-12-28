# Analytic error for the outer Gauss–Legendre integral

The 400-point Gauss–Legendre rule on $[0,1]$ has absolute error less
than $10^{-30}$ on each integral below. The estimate is uniform in
nonnegative integer indices $j,n,m$ with $j+2n,j+2m\le32$. It applies
to the exact nodes, weights and function values. Enclosures of these
quantities, including the evaluation of any inner integrals, must be
handled separately. The [rational checker](balanced_quadrature.py)
verifies the numerical inequalities in this proof and returns a
uniform error bound from `certify()`.

## Integrals

Let $P_{jn}(s)=P_n^{(3,j+1)}(2s-1)$ with the usual Jacobi
normalization $P_{jn}(1)=\binom{n+3}3$. Set
$$
 \ell=\frac25,\qquad s=\frac{1+24u^2}{25},\quad
 A=1-s,\quad U=\frac{16}{25}\left(s-\frac1{25}\right),\quad
 V=\frac8{25}(1+s),\quad W=A^2 .
$$
For $0\le u,y\le1$ write
$$
 B=\sqrt{V^2+4WU},\quad h=\frac{2U}{V+B},\quad
 \eta=\frac{Wh^2}{U},\quad t=1-hy,\quad
 D=U(1-y)(1+\eta y).
$$
Use the continuous extension at $U=0$. We estimate the error in
$$
 \int_0^1 f(u)\,du,\qquad
 f(u)=400s'(u)(1-s)^3 P_{jn}(s)J(s).
$$

For $j\ge1$, with $U_j$ the Chebyshev polynomial of the second kind,
put
$$
 \begin{aligned}
 D_j(s,t)&=(st)^{(j-1)/2}
 U_j'\left(\frac{A(1-t)+\ell^2}{2\ell\sqrt{st}}\right),\\
 J(s)&=\frac{2}{\pi j(j+2)(2\ell)^3}
 \int_0^1 h(1-t)^3P_{jm}(t)D^{3/2}D_j(s,t)\,dy .
 \end{aligned}
$$
Use the polynomial extension of $D_j$ described below.
For $j=0$ let
$$
 F(t)=\int_0^t v(1-v)^3P_{0m}(v)\,dv
$$
and use
$$
 J(s)=\frac{sF(1)}{\pi}
  \left(\arctan\frac{\sqrt U}{\ell^2}-\frac{\sqrt U}{4s}\right)
   -\int_0^1 h\frac{F(t)}{t^2}
       \frac{(A(1+t)+\ell^2)\sqrt D}{4\pi\ell^2}\,dy.
$$
The quotient $F(t)/t^2$ is a polynomial.

## A common ellipse

Take $\rho=7/5$. Use the closed filled ellipse with boundary
$u=\tfrac12+(z+z^{-1})/4$ for $|z|=\rho$. On this ellipse
$$
 |u|\le\frac{36}{35},\qquad |\operatorname{Im}u|\le\frac6{35}.
$$
Consequently
$$
 \operatorname{Re}s>\frac1{100},\quad |s|<\frac{11}{10},\quad
 |\operatorname{Im}s|<\ell,\quad |A|<2,\quad |s'|<2,\quad
 |U|<\frac7{10},\quad |V|<1,\quad \operatorname{Re}V>\frac8{25}.
$$
For example $\operatorname{Re}s\ge(1-24(\operatorname{Im}u)^2)/25$
and $|\operatorname{Im}s|\le48|u||\operatorname{Im}u|/25$.

The key factorization is
$$
 V^2+4WU=\frac{64}{25}s(A^2+\ell^2).
$$
Both $s$ and $A^2+\ell^2$ have positive real part. Taking their
principal square roots separately gives an analytic extension
$B=(8/5)\sqrt s\sqrt{A^2+\ell^2}$ with $\operatorname{Re}B>0$, since
each root has argument strictly between $-\pi/4$ and $\pi/4$.
Also $|B|<4$. Thus $|V+B|>8/25$, $|h|<5$, $|t|\le6$ and
$|1-t|\le5$. The identity
$$
 \eta=\frac{B-V}{B+V},\qquad
 1+\eta y=\frac{(1-y)V+(1+y)B}{V+B}
$$
removes the apparent division by $U$. For every real $0\le y\le1$
the last quotient is a ratio of numbers of positive real part.
It therefore avoids the nonpositive real axis and has modulus below
$(1+2\cdot4)/(8/25)<32$.

Use the analytic extensions
$$
 \sqrt U=\frac{8\sqrt6}{25}\,u,\qquad
 \sqrt D=\sqrt U\,\sqrt{1-y}\,\sqrt{1+\eta y}.
$$
Here the last square root is principal, and $\sqrt D$ is identically
zero at $y=1$. These extensions agree with the nonnegative square roots
on $[0,1]$, and $|\sqrt U|<1$, $|\sqrt D|<5$ on the ellipse.
For $z=\sqrt U/\ell^2=\sqrt{24}\,u$ we have $|z|<6$ and
$|\operatorname{Im}z|\le6/7$. Thus
$$
 \arctan z=\int_0^1\frac{z}{(1+i v z)(1-i v z)}\,dv
$$
extends analytically there and has modulus at most $6\cdot7^2<300$.

All nonvanishing and branch conditions hold on a neighborhood of the
closed ellipse, uniformly for $y\in[0,1]$ by compactness. Integration
in $y$ preserves analyticity by continuity and Morera's theorem.
Only the outer variable $u$ needs a complex extension.

## Bounds for the polynomials and integrands

For $|w|,|1-w|\le R$ with $R\ge1$, put
$$
 d_j=\left\lfloor\frac{32-j}{2}\right\rfloor,\qquad
 L_j(R)=2^{2d_j+j+4} R^{d_j}.
$$
For any $0\le n\le d_j$, the Jacobi expansion gives
$$
 P_{jn}(w)=\sum_{q=0}^n
 \binom{n+3}{q}\binom{n+j+1}{n-q}w^q(w-1)^{n-q}.
$$
The sum of the binomial products is $\binom{2n+j+4}{n}$ by
Vandermonde's identity. Hence $|P_{jn}(w)|\le L_j(R)$.

The Chebyshev recurrence $U_0=1$, $U_1(x)=2x$,
$U_{j+1}(x)=2xU_j(x)-U_{j-1}(x)$ gives
$U_j(x)=\sum_{k=0}^{\lfloor j/2\rfloor}(-1)^k\binom{j-k}k(2x)^{j-2k}$
by induction. Differentiating and canceling powers of $st$ gives
$$
 D_j(s,t)=2\sum_{0\le k<j/2}(-1)^k(j-2k)\binom{j-k}{k}
  (st)^k\left(\frac{A(1-t)+\ell^2}{\ell}\right)^{j-2k-1}.
$$
Here $|st|<7\le26^2$ and $|A(1-t)+\ell^2|/\ell<26$.
Using $\binom{j-k}k\le\binom jk$ gives
$|D_j|\le 2j\,2^j26^{j-1}$. The prefactor of the inner integral is
less than one for $j\ge1$, since $\pi>3$. Thus a bound on $|f|$ is
$$
 M_j=2\cdot400\cdot2^3 L_j(2)\,5^7 L_j(6)\,
       (2j\,2^j26^{j-1})\qquad (1\le j\le32).
$$
The factor $5^7$ bounds $|h(1-t)^3D^{3/2}|$.

For $j=0$ use
$$
 \frac{F(t)}{t^2}=\int_0^1 v(1-vt)^3P_{0m}(vt)\,dv .
$$
Since $|1-vt|\le(1-v)+v|1-t|\le5$, this gives
$|F(t)/t^2|\le5^3 L_0(6)$, and $|F(1)|\le L_0(1)$ directly.
Also $|\sqrt U/(4s)|<25$, $|A(1+t)+\ell^2|<15$ and
$1/(4\pi\ell^2)<2$. A bound on $|f|$ in this case is
$$
 M_0=2\cdot400\cdot2^3 L_0(2)
 \left(2L_0(1)(300+25)+5\cdot5^3L_0(6)\cdot15\cdot5\cdot2\right).
$$

## Error of the quadrature rule

Let $M=\max_{0\le j\le32}M_j$. The Laurent expansion of
$f(\tfrac12+(z+z^{-1})/4)$ has equal coefficients at degrees
$k,-k$ by inversion symmetry. By Cauchy's estimate each coefficient
has modulus at most $M\rho^{-|k|}$. On $|z|=1$ a symmetric truncation
through degrees $\pm(2N-1)$ is a polynomial of degree at most $2N-1$
in $u$, since $z^k+z^{-k}=2T_k(2u-1)$ for the first-kind Chebyshev
polynomial. Thus on $[0,1]$ the uniform approximation error is at most
$2M\rho^{1-2N}/(\rho-1)$.

The $N$-point Gauss–Legendre rule integrates this polynomial exactly.
Indeed dividing by the shifted degree-$N$ Legendre polynomial leaves
a remainder of degree below $N$ and a quotient orthogonal to the
Legendre polynomial. The remainder is integrated by interpolation at
the nodes. The weights are positive because applying exactness to the
square of each cardinal polynomial gives the corresponding weight.
They sum to one by exactness on constants. Hence the quadrature error
is at most twice the uniform approximation error. For $N=400$ the
checker verifies by rational arithmetic
$$
 M<2^{285},\qquad
 \left|\int_0^1 f(u)\,du-\sum_{\nu=1}^N w_\nu f(u_\nu)\right|
 \le \frac{4M\rho^{1-2N}}{\rho-1}<10^{-30}.
$$
