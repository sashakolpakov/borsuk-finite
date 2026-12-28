# A weighted obstruction for the entire balanced section

**Theorem.** Consider any finite list of quaternionic unit vectors in
$\mathbb H^5$ with
$$
 |X_1|^2+|X_2|^2=|X_3|^2+|X_4|^2 .
$$
With any nonnegative weights of sum one, the list contains an independent
sublist of weight greater than $0.0227619>1/44$. Independence means the
absence of an orthogonal pair. The proof uses a computer-assisted
integral inequality with outward error bounds.

These projectors lie in an affine space of dimension 43. This result
rules out an independence-ratio proof of a 45-part lower bound on
this entire section, even after changing its radial law. The
[ordinary cap estimate](balanced_caps.md) and the [simpler independent
set](balanced_independent.md) give a contrasting pair of estimates
for one particular distribution. No upper bound of 44 on the ordinary
chromatic number follows from these calculations.

## A common random test

Write $z=|X_5|^2$ and express the vector as
$$
 X=(\sqrt{(1-z)/2}\,U,\sqrt{(1-z)/2}\,V,\sqrt z\,W)
$$
with unit $U,V\in\mathbb H^2$, $W\in\mathbb H$. Map it to a pair
of unit vectors in $\mathbb H^3$ by splitting its last coordinate
equally across the two blocks,
$$
 X_L=(\sqrt{1-z}\,U,\sqrt z\,W),\qquad
 X_R=(\sqrt{1-z}\,V,\sqrt z\,W).
$$
The sum of the two inner products for any pair is twice the original
inner product. Fix unit test directions $L,R$ in the two blocks.
Let $a=L^*X_L$, $b=R^*X_R$. With $\ell=2/5$, retain the point when
$$
 K(a,b)=\mathbf 1_{\{|a|^2+|b|^2>1+|a\bar b-\ell|^2\}}=1.
$$
This is independent for every choice of $L,R$. To see this apply the
[Cauchy–Schwarz computation](balanced_independent.md) to the two
unit blocks, with $w=w'=0$ and $\lambda=\ell$. It uses only the
norms of the components perpendicular to the two test directions.
The condition depends only on the projector.

Let $\mu$ be the law on the real four-ball obtained by projecting
uniform probability on $S^{11}$ to four coordinates. The squared
radius $c$ has density $20c(1-c)^3$. Use the probability density
relative to $\mu$
$$
 w(c)=\frac{325-1050c+868c^2}{\int_0^1(325-1050v+868v^2)20v(1-v)^3\,dv}.
$$
The numerator is positive by its discriminant and is at most $325$
on $[0,1]$. Draw a quaternion $q$ from this law. Independently
draw $Y_1,Y_2$ uniformly on the unit sphere in $\mathbb H^2$.
Take
$$
 L=(\sqrt{1-c}\,Y_1,q),\qquad R=(\sqrt{1-c}\,Y_2,q),
 \qquad c=|q|^2 .
$$

At any fixed point $X$, the variable $\bar q W$ has the same law as
$q$. Conditional on $\bar q W$, the two coordinates $a,b$ are
independent with common distribution
$$
 \sqrt z\,\bar q W+\sqrt{(1-z)(1-c)}\,U_0 ,
$$
where $U_0$ is the projection of uniform measure on $S^7$ to four
coordinates. In particular, the retention probability depends only
on $z$. We prove the following bound, with no sampling assumption
on $X$,
$$
             P(z)>0.023292075>1/43,\qquad 0\le z\le1/2.         \tag{1}
$$
If the weight in $z>1/2$ is $b_0$, this portion is independent by
Bessel's inequality. On the rest the common random test gives an
independent sublist of weight at least $p(1-b_0)$ for
$p=0.023292075$. Thus the desired weight is at least
$\max\{b_0,p(1-b_0)\}\ge p/(1+p)>0.0227619$.

## A spectral formula for the probability

Let $T_z$ be the [conditional averaging operator](balanced_operator.md)
just described, and let $M_w$ denote multiplication by $w(|a|^2)$.
The conditional independence and self-adjointness of $T_z$ identify
the density of $(a,b)$ relative to $\mu\otimes\mu$ with the integral
kernel of $T_zM_wT_z$. Indeed this holds on every product of two
bounded functions, hence on all measurable rectangles. The kernels
are square integrable for $z\le1/2$, so
$$
                 P(z)=\langle K,T_zM_wT_z\rangle_{\rm HS}.
$$

Use the notation $P_{jn}(s)=P_n^{(3,j+1)}(2s-1)$ for the Jacobi
polynomials in the spectral formula. Write $s=|a|^2,t=|b|^2$,
$\xi=\operatorname{Re}(a\bar b)/\sqrt{st}$, and
$d\beta(s)=20s(1-s)^3ds$. The zero radii are null. Put
$$
 \begin{aligned}
 N_{jn}&=\int s^j P_{jn}(s)^2\,d\beta(s),\\
 W_{jnm}&=\int s^j P_{jn}(s)P_{jm}(s)w(s)\,d\beta(s),\\
 A_{jnm}&=\int K(a,b)(st)^{j/2}P_{jn}(s)P_{jm}(t)
                  U_j(\xi)\,d\mu(a)d\mu(b).
 \end{aligned}
$$
Here $U_j$ is the Chebyshev polynomial of the second kind. The
addition formula on $S^3$ for an orthonormal real basis in degree
$j$ is $(j+1)U_j(\xi)$, with probability normalization. Indeed
rotation invariance makes the sum of the products a polynomial in
the inner product, orthogonal to lower degrees for weight
$\sqrt{1-\xi^2}$. Its value at one is the dimension $(j+1)^2$.

The matrix of $M_w$ preserves each angular harmonic, with radial
entries $W_{jnm}/\sqrt{N_{jn}N_{jm}}$. These vanish for $|m-n|>2$
by orthogonality, since $w$ is quadratic. Compress $T_zM_wT_z$ to
degrees at most 32 on both sides. The inner product with $K$ is
the degree-at-most-32 polynomial
$$
 B(z)=\sum_{\substack{j+2n,j+2m\le32\\ |n-m|\le2}}
 \frac{(j+1)A_{jnm} W_{jnm}}{N_{jn}N_{jm}}\,
 \frac{z^j P_{jn}(z)P_{jm}(z)}
      {\binom{n+3}3\binom{m+3}3}.                            \tag{2}
$$
This follows by multiplying the two eigenvalues from the operator
formula and summing over an orthonormal basis of angular harmonics.

Let $S(z)$ denote the sum of the fourth powers of eigenvalues in
degrees strictly above 28, with multiplicity. Every omitted nonzero
matrix entry has **both** degrees above 28, because their difference
is at most four. In the squared Hilbert–Schmidt norm of the omitted
entries use $\lambda_i^2\lambda_j^2\le(\lambda_i^4+\lambda_j^4)/2$
and the bound $\|w\|_\infty^2$ on each row and column sum of squares
of the multiplication matrix. Since $K$ is an indicator its squared
norm is $A_{000}$. Cauchy–Schwarz gives
$$
       |P(z)-B(z)|\le \|w\|_\infty\sqrt{A_{000}S(z)} .          \tag{3}
$$

## Evaluation of the indicator integrals

Conditional on $s,t$, the two directions under $\mu\otimes\mu$ are
independent and uniform on $S^3$. The density of $\xi$ is
$2\sqrt{1-\xi^2}/\pi$. The condition $K=1$ is $\xi>C$ with
$$
 C=\frac{(1-s)(1-t)+\ell^2}{2\ell\sqrt{st}},\qquad
 D=4\ell^2 st-((1-s)(1-t)+\ell^2)^2.
$$
Only $D>0$ contributes. With $v=1-t$ this is
$D=U-Vv-Wv^2$ in the [quadrature notation](balanced_quadrature.md).
It requires $s>\ell^2/4$ and $0\le v<h$. Here $h\le1$ since
$D$ is nonpositive at $v=1$. Put $s=(1+24u^2)/25$.

For $j>0$ the spherical integral is
$$
 \frac2\pi\int_C^1 U_j(x)\sqrt{1-x^2}\,dx
    =\frac{2(1-C^2)^{3/2}U'_j(C)}{\pi j(j+2)} .
$$
This follows by differentiation using the Chebyshev equation.
Multiplying by $st(st)^{j/2}$ gives exactly the $D^{3/2}D_j$ term
in the quadrature formula. The polynomials
$R_j=(st)^{j/2}U_j(C)$ and $D_j=(st)^{(j-1)/2}U'_j(C)$ obey the
recursions used in the code by differentiating the Chebyshev
recursion before scaling.

For $j=0$ put $H(C)=(\arccos C-C\sqrt{1-C^2})/\pi$. Integration
by parts in $t$, using the primitive
$F(t)=\int_0^t v(1-v)^3P_{0m}(v)\,dv$, gives the boundary term
$sF(1)H(\ell/(2\sqrt s))$ at one and zero at $1-h$. The integral
subtracted involves
$$
 s\,\frac{d}{dt}H(C)
 =\frac{((1-s)(1+t)+\ell^2)\sqrt D}{4\pi\ell^2t^2}.
$$
Thus both cases give precisely the integrals treated in the
[analytic estimate](balanced_quadrature.md).

The inner integrals in $v$ are polynomials times $\sqrt D$. With
$\eta=Wh^2/U$, substitution $v=hy$ gives the moments
$$
 \int_0^h v^k\sqrt{D}\,dv
 =h^{k+1}\sqrt U\,\mathrm B(k+1,3/2)
       \,{}_2F_1(-1/2,k+1;k+5/2;-\eta).
$$
This is Euler's beta integral. Degrees through 36 suffice since
$3+2+(j-1)+m\le36$. For $j=0$, $F(t)/t^2$ is a polynomial of
degree $m+3$. The program stores moments in reverse order so that
a coefficient of a polynomial product computes the required sum.

## Reproduction

Use Python with `python-flint==0.9.0` and run
`python3 -B notes/research/balanced_universal.py` from the repository
root. This runs all three checks.

1. The [outer error](balanced_quadrature.py) is less than $10^{-30}$.
   The [main program](balanced_universal.py) uses 230-bit Arb ball
   arithmetic for the 400 nodes, weights, hypergeometric functions,
   moments and sums. It enlarges every $A_{jnm}$ by $10^{-24}$ in
   each direction to account for analytic quadrature error.
2. The [spectral tail calculation](balanced_tail.py) bounds $S(z)$
   on each of the 32 intervals $[i/64,(i+1)/64]$, $0\le i<32$.
   Its derivation is in the [operator proof](balanced_operator.md).
3. On each interval the program converts (2) to the Bernstein
   basis and takes the smallest lower endpoint of the coefficient
   enclosures. Subtracting (3) gives a lower bound on that entire
   interval. The smallest bound rounded down to billionths is
   $23292076/10^9$, proving (1).

The numerical parts rely on rigorous real ball arithmetic and the
analytic bounds above. These research checks are separate from the
Lean results in the repository.
