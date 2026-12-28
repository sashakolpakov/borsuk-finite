# Checking the three hypotheses of the real order-nine theorem

This note matches the [original real paper](../../manuscript/hexagon-v1/finite44.pdf) to the objects in
[RealNine.lean](../../verification/FiniteBorsuk/RealNine.lean). The [axiom report](lean.txt) prints all three
propositions. The section on `Major` gives another proof of the uniform
estimate in the paper, using the three components in the orthogonal
splitting. It also explains the weaker bound that suffices in Lean.

Write $D=\{x\in\mathbb R^9:1/2\le\|x\|\le1\}$ and $V=|D|$.
Let $\lambda$ be normalized volume on $D$. For $i=7,8$ put

$$
 m_i=\int_{1/2}^1 r^i\,dr=\frac{1-2^{-i-1}}{i+1},\qquad
 d\rho_i(r)=\mathbf 1_{[1/2,1]}(r)\,r^i\,dr/m_i .
$$

Let $B$ be the product of the local complements with Haar probability,
$\psi$ the null chart, and $U$ a uniform vector in $\widehat{\mathbb Z}^9$
independent of $b\in B$. Put $M_j=\prod_{p\le j}p^j$. The two unmarked
laws in [RealLaws](../../verification/FiniteBorsuk/RealLaws.lean) are

$$
 \lambda\otimes\tau_j,\quad \tau_j=\mathcal L(\psi(b)+M_j U),
 \qquad
 \lambda\otimes\tau,\quad \tau=\mathcal L(\psi(b)).
$$

Indeed the polar decomposition of normalized volume is uniform
direction times $\rho_8$. The coordinate truncation to the cube has
no effect on vectors of norm at most one. The symbol $\mathcal L$
denotes distribution.

## Riemann

Fix $j$ and the observation level $m$. Take $s=\max(j,m)$ and $Q=M_s$.
Consider the residue vectors modulo $Q$ reducing modulo $M_j$ to
the chart image. Call this finite nonempty set $R$. The projection
of $\tau_j$ modulo $Q$ is uniform on $R$. To see this, the complementary
coordinate of the chart is $2b$. At odd primes this determines $b$
at the full prescribed precision. At two it determines $b$ up to one
binary digit in each complementary coordinate, and changing that last
digit leaves the term $-2Q_p(b)$ unchanged at the prescribed precision.
Here $Q_p$ denotes the local quadratic form. Thus the fibers of the
reduced chart have equal Haar mass. Independent noise $M_j U$
chooses each higher lift with equal probability. The argument includes
$M_j=1$, when there is no constraint.

For a continuous test $F$ on the real cube times the observed residues
and a single $a\in R$, the points $x/N$ with $x\equiv a\bmod Q$ form a
translated mesh of spacing $Q/N$. At fixed $a$ one has

$$
 (Q/N)^9 \sum_{\substack{x\equiv a\bmod Q\\x/N\in D}}
 F(x/N,a\bmod M_m)
 \longrightarrow
 \int_D F(u,a\bmod M_m)\,du .
$$

On each half-open mesh cube extend its value at the mesh vertex
constantly, setting the value to zero for vertices outside $D$.
These functions are uniformly bounded, eventually supported on
$[-2,2]^9$, and converge at every point off the two boundary spheres.
Dominated convergence proves the display. Apply it to the constant
one as well. Summing over $R$ and dividing cancels the common mesh
factor and leaves the average of the normalized integrals over $R$.
The condition $x/N\in D$ already implies the coordinate bounds of
[RealGrid](../../verification/FiniteBorsuk/RealGrid.lean). This is the asserted weak
limit for the exact lists, including along $N=16M_j(r+1)$.

## Major

Let $\tau_*$ be $\tau$ or any $\tau_j$. Given any marked probability
with first marginal $\lambda\otimes\tau_*$, project its mass on the
true mark to a measure with density $0\le f\le1$ relative to that
marginal. The two factors in the pair integral are independent copies
of the marked probability. Thus the kernel sees the product of two
copies of $f$. This remains true when conditional marks are randomized.

For a character of order $q$, the value at one is a primitive
$q$-th root of unity. Continuity and the density of the integers
show that the character factors through reduction modulo $q$.
The character is trivial for $q=1$. For the others, write
$\xi=A u+Z+C v$ in the local plane splitting modulo $q$. For either
law $A$ is independent of $(Z,C)$. Prescribed digits of $A$ equal one
and the finer lift digits come from independent uniform noise. The
marginal of $Z$ has density at most $2^7$ with respect to uniform
probability on the free rank-seven complement. At odd primes the
complementary chart coordinate is uniform, and at two multiplication
by two loses at most one digit per coordinate. The plane Gram matrix
has unit determinant, so the induced complementary pairing remains
unimodular modulo each prime power, hence modulo $q$.

Condition on both plane coefficients $A,A'$. In
$\xi\cdot\xi'=AC'+CA'+Z\cdot Z'$ absorb the first two terms into
separate factors of absolute value one. Integrate out the remaining
coordinates of each factor given its real argument and $Z$.
Writing the resulting functions relative to normalized volume times
uniform probability on the complement, their squared $L^2$ norms
are at most $2^7$ each. Indeed each absolute value is bounded by the
marginal density $w$ of $Z$, and $\int w^2\le\|w\|_\infty\int w$.

The finite Fourier matrix with normalized counting measure has
operator norm $q^{-7/2}$. Its rows are orthogonal by unimodularity and
primitivity, and there are $q^7$ of them. The Archimedean factor has
operator norm at most $\min(1,V^{-1}|t|^{-9/2})$ with value bounded by
one at $t=0$, by Cauchy–Schwarz and the
[normalized Plancherel estimate](../../verification/FiniteBorsuk/Plancherel.lean).
Apply the latter bound in the real variable and sum the squares over
residues, then apply the finite estimate for each real argument.
Averaging over $A,A'$ preserves the estimate. Including the kernel
factor $c^2$ from the next section yields an admissible constant

$$
 D_0=2^{10} c^2\max(1,V^{-1})
$$

in front of $q^{-3}(1+|t|)^{-3}$. For $|t|\le1$ the loss in replacing
one by $(1+|t|)^{-3}$ is at most eight. For $|t|\ge1$ the same
factor suffices for $|t|^{-9/2}$. The bound is uniform in $j$.

The [Lean bound](../../verification/FiniteBorsuk/RealMixed.lean) takes a different
route. At fixed noise in the two lifts, Cauchy–Schwarz and translation
in the chart give a squared arithmetic bound of $(4/q)^7$. At fixed
arithmetic coordinates Plancherel gives decay of order $9/2$ in $t$.
If the two estimates are $|I|\le A$ and $|I|\le B$, then
$|I|^3\le A^2 B$. This gives
$|I|\le C q^{-7/3}(1+|t|)^{-3/2}$ for a fixed $C$.
There are at most $q$ characters of order $q$. The numerical series
is bounded by a multiple of $\sum_{q\ge1}q^{-4/3}$, and the integral
over the real variable converges. The estimate with inverse cubes
above also implies this weaker bound since $q,1+|t|\ge 1$.

## Formula

For continuous real $g,h$ on $D$, consider the signed measure obtained
by pushing $g(x)h(y)\,d\lambda(x)d\lambda(y)$ forward under $x\cdot y$.
Its Fourier transform, taken with the positive sign, is integrable by
the preceding real estimate. Write $x=r\omega$ and
$y=s(a\omega+\sqrt{1-a^2}\,\theta)$ with $\theta$ uniform on the
unit sphere perpendicular to $\omega$. The spherical coordinate $a$
has density $(35/32)(1-a^2)^3$ on $[-1,1]$, since the integral of
$(1-a^2)^3$ there is $32/35$. Substitution $u=rsa$ gives a continuous
density near $u=0$. The lower bound $rs\ge1/4$ allows dominated
convergence in this substitution.

At zero the Jacobian $1/(rs)$ changes the radial laws to $\rho_7$ and
contributes $(m_7/m_8)^2$. Fourier inversion therefore gives

$$
 \int_{\mathbb R}\iint e^{2\pi i t x\cdot y}g(x)h(y)
 \,d\lambda(x)d\lambda(y)\,dt
 =
 \frac{35}{32}\left(\frac{m_7}{m_8}\right)^2
 \int g(r\omega)h(s\theta)\,d\rho_7(r)d\rho_7(s)d\kappa(\omega,\theta),
$$

where $\kappa$ is the common rotation of the first two coordinate axes.
Both sides are continuous bilinear forms on $L^2(\lambda)$.
The left uses the integrable operator norm bound. The right uses
Cauchy–Schwarz and the bounded ratio of radial densities.
Continuous approximation thus gives the identity for measurable
$L^2$ factors.

For the marked law at the target, pull its selected density back by
the chart and fix $b,b'$. Apply the display to the two resulting
functions of the real variable. Multiply by the character of
$\psi(b)\cdot\psi(b')$, take real parts and integrate over $b,b'$.
The same integrable real bound, uniform in the parameters, justifies
interchanging the parameter integrals with the outer frequency
integral after evaluating the inner bilinear form. Equivalently,
one can first average the two factors over each of the finitely many
residue classes where the character is constant on pairs. The
constant $c=\sqrt{32/35}\,m_8/m_7$ used in the Lean kernel cancels
the factor on the right. The remaining radial averages and the real
part of the character give exactly the expression in `Formula`.
