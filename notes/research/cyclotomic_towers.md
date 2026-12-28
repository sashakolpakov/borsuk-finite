# A coloring bound for cyclic orbits of prime-power order

Let $N=p^m$ with $p$ prime and $m\ge1$, write
$\zeta=\exp(2\pi i/N)$, and let $w_a\ge0$ for $a\in\mathbb Z/N$
satisfy $w_{-a}=w_a$, $w_0=0$. Consider the real Gram kernel
$$
 K(x-y)=\sum_a w_a\zeta^{a(x-y)},\qquad x,y\in\mathbb Z/N.
$$
The associated full orbit has affine dimension
$d=|\{a:w_a>0\}|$. Indeed the Fourier vectors are orthogonal and
the constant vector is in the kernel of the Gram matrix. Explicitly a
pair $a,-a$ with $a\ne-a$ gives the two real coordinates
$\sqrt{2w_a}(\cos(2\pi ax/N),\sin(2\pi ax/N))$. A nonzero frequency
of order two gives one coordinate. A constant term can always be
discarded because it leaves distances unchanged.

**Theorem.** Let $K_0$ be a real field containing all weights. Suppose
$$
 K_0\cap\mathbb Q(\zeta)\ \subseteq\ \mathbb Q(\zeta_p),
 \qquad \zeta_p=\zeta^{p^{m-1}}.
 \tag{1}
$$
Then the full orbit can be partitioned into at most $d+1$ sets of
strictly smaller diameter whenever $d>0$.

This covers rational weights throughout every prime-power tower,
arbitrary real weights at prime order, and weights in the maximal
real subfield of $\mathbb Q(\zeta_p)$ at every height. A number field
of degree prime to $p$ also satisfies (1), since the extension from
$\mathbb Q(\zeta_p)$ to $\mathbb Q(\zeta)$ has degree $p^{m-1}$.
For example $\mathbb Q(\sqrt 5)$ works throughout all odd-prime
towers. The coloring remains proper on a subfamily retaining the
original diameter. A subfamily can have smaller diameter and new
diameter pairs, and can also have lower affine dimension.

## The coloring

Assume $d>0$. Put $\alpha=\min_x K(x)$. Then $\alpha<0$ since
$\sum_x K(x)=0$ and $K(0)>0$. The squared distances are
$2(K(0)-K(x-y))$. Call $x$ a contact difference if $K(x)=\alpha$.
List the valuations of the contact differences in increasing order
$v_1<\cdots<v_k$, all in $\{0,\ldots,m-1\}$. For each $i$ let
$$
 R_i=\{u\bmod p: u\in\mathbb Z,\ p\nmid u,\ K(p^{v_i}u)=\alpha\},
 \qquad r_i=|R_i|.
$$

On $\mathbb Z/p$ color the graph whose allowed differences are
$R_i$. The set $R_i$ is symmetric and contains no zero, so a greedy
coloring needs at most $r_i+1$ colors. For a vertex of the original
orbit take the tuple of these colors applied to its respective base-$p$
digits in positions $v_i$, numbering from zero. If $x-y=p^{v_i}u$
modulo $N$ with $u$ a unit, the lower $v_i$ digits of $x,y$ agree.
Thus the difference of the digits in position $v_i$ is $u$ modulo $p$.
There is no borrow from lower positions, and changing representatives
by $N$ has no effect. This gives a proper coloring with at most
$\prod_i(1+r_i)$ colors. If an orbit point occurs repeatedly, choose
any one representative for it.

It remains to prove
$$
        d\ \ge\ \sum_{i=1}^k r_i\prod_{j<i}(1+r_j)
          =\prod_{i=1}^k(1+r_i)-1. \tag{2}
$$

## A prime Fourier minor

We recall Chebotarev's Fourier minor theorem, also used in
[Tao's prime cyclic uncertainty principle](https://arxiv.org/abs/math/0308286).
Every square minor of $(\zeta_p^{ab})_{0\le a,b<p}$ is nonzero.
Here is a short proof. For distinct row indices $a_i$ and distinct
column indices $b_j$ of a minor of size $l$, put
$D(X)=\det(X^{a_i b_j})$. In the formal expansion of $D(e^t)$,
the first possible nonzero coefficient has degree $L=l(l-1)/2$.
Indeed, expand each column in the vectors $(a_i^s)_i$ with
coefficients $b_j^s t^s/s!$. A repeated $s$ gives determinant zero.
The coefficient in degree $L$ is therefore
$$
 \frac{\prod_{i<j}(a_j-a_i)\prod_{i<j}(b_j-b_i)}
      {\prod_{s=0}^{l-1}s!}.
$$
It is nonzero modulo $p$. Since $e^t-1$ begins with $t$, this is
also the value at 1 of the integer polynomial $D(X)/(X-1)^L$.
Vanishing at $\zeta_p$ would make that polynomial divisible by
$1+X+\cdots+X^{p-1}$, forcing its value at 1 to be divisible by $p$.
In particular, a nonzero polynomial of degree below $p$ vanishing
at $r$ distinct $p$-th roots of unity must have at least $r+1$
nonzero coefficients.

## Separating the orders of the frequencies

Put $F=K_0(\zeta_p)$. Condition (1) implies
$[F(\zeta):F]=p^{m-1}$. To see this, the Galois group of
$K_0(\zeta)/K_0$ restricts to a subgroup of the cyclotomic Galois
group with fixed field $K_0\cap\mathbb Q(\zeta)$ in $\mathbb Q(\zeta)$.
Thus it contains all automorphisms fixing $\zeta_p$, and restricting to
the subgroup fixing $F$ gives the asserted degree. Consequently
$\zeta^a$ for $0\le a<p^{m-1}$ are an $F$-basis. Regroup this basis
as $1$ and the disjoint lists
$$
 \zeta_{p^t}^a,\qquad
 2\le t\le m,\quad 1\le a<p^{t-1},\quad p\nmid a,
 \qquad \zeta_{p^t}=\zeta^{p^{m-t}} .
$$
Disjointness follows from the exact valuation $m-t$ of
$p^{m-t}a$. Denote the $F$-span of the list for $t$ by $E_t$ and
put $E_1=F$. The sum of the $E_t$ is direct.

A frequency of exact order $p^l$ has the form $p^{m-l}b$, where
$b$ is a unit modulo $p^l$. Write $W_l(b)=w_{p^{m-l}b}$. At an
argument $p^v u$ with $u$ a unit, its character is 1 for $l\le v$.
For $l>v$ its value is $\zeta_{p^{l-v}}^{bu}$, in $E_{l-v}$.
In particular for $t\ge2$ **only** order $p^{v+t}$ contributes to
the $E_t$ component.

More precisely, for $l=v+t$, $t\ge2$, group the frequencies by
$b\bmod p^t$. For $a$ a unit with $1\le a<p^{t-1}$ put
$$
 M_{a,s}=\sum_{b\equiv a+s p^{t-1}\bmod p^t} W_l(b),
       \qquad 0\le s<p,
$$
where $b$ ranges over units modulo $p^l$. Their contribution is
$$
 \zeta_{p^t}^{au}
       \sum_{s=0}^{p-1} M_{a,s}\,\zeta_p^{su}. \tag{3}
$$
The first factor is a basis element of $E_t$ times a nonzero scalar
in $F$, by reducing $au$ modulo $p^{t-1}$. Distinct $a$ give distinct
basis elements. Thus when the $E_t$ component vanishes each inner
sum in (3) must vanish separately. The coefficients $M_{a,s}$ are
independent of $u$.

## Counting from the top nonzero component

Let $h$ be the largest index with a nonzero component of $\alpha$
in $E_h$. Such an index exists since $\alpha<0$. For each $i$ set
$l_i=h+v_i$. Necessarily $l_i\le m$ by the component description
when $h\ge2$, and by $v_i<m$ when $h=1$.

First, the support of $W_{l_i}$ projects onto at least $r_i$
different residue classes modulo $p^h$.

* For $h\ge2$ choose a fixed basis coordinate $\zeta_{p^h}^{a_*}$
  where $\alpha$ has nonzero coefficient. For each unit $u$ giving
  a contact at valuation $v_i$, formula (3) requires at least one
  supported $b$ with $bu\equiv a_*\bmod p^{h-1}$. Different $u\bmod p$
  require different $b\bmod p$, proving the claim.
* For $h=1$ all higher components vanish. The order-$p$ part after
  evaluation and the constant part give
  $$
   C-\alpha+\sum_{a=1}^{p-1} M_a\,\zeta_p^{au}=0,
   \quad
   C=\sum_{l\le v_i}\sum_b W_l(b),\qquad
   M_a=\sum_{b\equiv a\bmod p}W_{v_i+1}(b).
  $$
  This polynomial in $\zeta_p^u$ has nonzero constant term since
  $C\ge0>\alpha$. It vanishes at all $r_i$ prescribed roots.
  The Fourier minor bound gives at least $r_i$ nonzero $M_a$.

Next fix any $j<i$. At every contact of valuation $v_j$ the order
$p^{l_i}$ terms contribute to $E_t$ with
$t=l_i-v_j=h+v_i-v_j>h$. This component vanishes. In (3) every
occupied class modulo $p^{t-1}$ has a nonzero polynomial because
the weights are nonnegative. It vanishes at the $r_j$ distinct
roots indexed by $R_j$. The Fourier minor bound therefore forces
at least $r_j+1$ occupied lifts of this class modulo $p^t$.

As $j$ ranges backwards from $i-1$ to 1, the corresponding $t$
increase strictly from at least $h+1$ to at most $l_i$. Between
these levels the number of occupied classes cannot decrease.
Starting with the bound modulo $p^h$ proves
$$
 |\operatorname{supp} W_{l_i}|\ \ge\ r_i\prod_{j<i}(1+r_j).
$$
The $l_i$ are distinct. Summing over these disjoint frequency orders
proves (2) and the theorem.

## Higher coefficient fields and unrestricted weights

Keep $d>0$. At higher coefficient conductors one can still count a separated
subsequence of contact valuations. We give the Fourier fact needed
for that argument together with an independent criterion for
arbitrary real weights.

### A prime-power Fourier minor

Call a set $A\subseteq\mathbb Z/p^b$ balanced if at every level
$1\le l\le b$ the counts in all residue classes modulo $p^l$ differ
by at most one. The following implication is part of the universal
sampling theorem of [Osgood, Siripuram and Wu, Theorem 4](https://arxiv.org/pdf/1204.0992#page=7).
See also [Alexeev, Cahill and Mixon, Theorem 9](https://arxiv.org/pdf/1110.3548#page=12)
for the determinant argument used below.
For a balanced row set $A$, any square minor of the Fourier matrix
on $\mathbb Z/p^b$ with rows $A$ is nonsingular. In particular a row
set with distinct residues modulo $p$ is balanced, and the statement
also holds with rows and columns exchanged.

Here is the determinant argument. Write the row exponents as
$0\le a_1<\cdots<a_l<p^b$. The alternating polynomial
$\det(X_j^{a_i})$ is divisible in $\mathbb Z[X_1,\ldots,X_l]$
by $\prod_{i<j}(X_j-X_i)$. The quotient has value
$$
                 \prod_{i<j}\frac{a_j-a_i}{j-i}
$$
at $(1,\ldots,1)$. To compute this value, put $X_j=e^{jt}$ and
compare lowest powers of $t$ as in the prime case. The $p$-adic
valuation of the numerator is the sum over levels $s\ge1$ of the
number of pairs of row indices congruent modulo $p^s$. At each
level the pair count is the sum of $\binom u2$ over the residue
class sizes $u$. Balanced sizes give exactly the same count as the
consecutive indices $1,\ldots,l$ in the denominator. Higher levels
past $b$ contribute zero. The quotient at the all-ones point is
therefore a $p$-adic unit.

Evaluate the determinant at any distinct $p^b$-th roots $X_j$.
Reduction of $\mathbb Z[\zeta_{p^b}]$ modulo $1-\zeta_{p^b}$ gives
$\mathbb F_p$ because $\Phi_{p^b}(1)=p$. The quotient reduces to
its nonzero value at the all-ones point and the Vandermonde product
is nonzero over $\mathbb C$. This proves the minor assertion.

**Unrestricted weights with balanced support.** If
$\{0\}\cup\{a:w_a>0\}$ is balanced modulo $p^m$, the full orbit
admits a $(d+1)$-coloring with no coefficient-field restriction.
Indeed $K(x)-\alpha$ has exactly those $d+1$ supported frequencies.
Vanishing at any $d+1$ distinct arguments contradicts the minor
assertion applied to its columns. The diameter graph on the labels
has degree at most $d$, so greedy coloring suffices.

### Separated contact valuations

Suppose $1\le b\le m$ and
$$
 K_0\cap\mathbb Q(\zeta)\subseteq\mathbb Q(\zeta_{p^b}).
$$
Choose any subset of the contact valuations with successive gaps
at least $b$, and relabel these $v_1<\cdots<v_k$ with the
corresponding $R_i,r_i$. Then **(2) still holds for this subset**.
If the full valuation list has the gap property this proves the
same $d+1$ coloring bound. With $b=m$ the assertion applies to
arbitrary real weights whenever all contacts have one valuation.

For the proof use $F=K_0(\zeta_{p^b})$. The basis over $F$ now
consists of $1$ and the lists
$$
 \zeta_{p^t}^{a},\qquad
 b<t\le m,\quad 1\le a<p^{t-b},\quad p\nmid a.
$$
Use $E_b=F$ and let $h\ge b$ be the index of the highest nonzero
component of $\alpha$ for this decomposition. Write $a'$ for the
unit frequency index in $W_l(a')$. For $t=l-v>b$, the order $p^l$
contribution to the argument $p^v u$ splits by $a\bmod p^{t-b}$.
Each group gives
$$
 \zeta_{p^t}^{au}
 \sum_{s=0}^{p^b-1} M_{a,s}\,\zeta_{p^b}^{su},
 \qquad
 M_{a,s}=\sum_{a'\equiv a+s p^{t-b}\bmod p^t} W_l(a').
$$
The same distinct-basis argument as in (3) applies.

If $h>b$, use the single order $l=h+v_i$ for contact $i$.
As before, fixing a nonzero coordinate of $\alpha$ requires at least
$r_i$ distinct unit frequency classes modulo $p^{h-b}$, since that
modulus is divisible by $p$.

If $h=b$, use all orders $v_i<l\le\min(v_i+b,m)$ together.
At contacts $p^{v_i}u$, the components above $E_b$ vanish. In $E_b$
the equation $K(p^{v_i}u)-\alpha=0$ is a linear combination of
$p^b$-th root powers with constant coefficient
$\sum_{l\le v_i}\sum_{a'} W_l(a')-\alpha>0$. An order $p^l$ from the
indicated window contributes at exponent $p^{b-(l-v_i)}a'$ modulo
$p^b$. These exponents recover $l$ by their exact valuations and
then $a'\bmod p^{l-v_i}$. Choose one contact unit $u$ for each residue
in $R_i$. They are distinct modulo $p$. By the prime-power minor
assertion at least $r_i$ nonconstant exponents occur. Thus the number
of supported classes modulo $p^{l-v_i}$, summed over the orders in
the window, is at least $r_i$.

For either choice, fix a used order $l$ and consider each earlier
contact valuation $v_j$, starting at $j=i-1$ and going downwards.
We have $t=l-v_j>h$ by the gap condition, hence every occupied class
modulo $p^{t-b}$ gives a nonzero polynomial in the displayed group
sum that vanishes at one chosen unit for each residue in $R_j$.
The prime-power Fourier minor gives at least $1+r_j$ occupied lifts
modulo $p^t$. These steps fit without overlap. The first starting
exponent $t-b$ is at least $l-v_i$, and the next starting exponent
is always at least the previous ending exponent. Thus each factor
$1+r_j$ multiplies the support count already obtained. Finally,
the frequency orders used for different $i$ are disjoint in both
cases. This proves (2).

These arguments leave open arbitrary weights with unbalanced
support and several closely spaced contact valuations. They also
leave open products of noncyclic groups and arbitrary subsets of a
cyclic orbit whose diameter changes.
