# A feasible three-point relaxation at cardinality 1340

Let $X$ consist of the 112 signed coordinate pairs and the 128 vectors
$(\pm1/2)^8$ with an even number of minus signs. Identify the first and last
four coordinates with quaternions, and put $h(a,a')=a^*a'$. On $V=X^2$,
of size $n=57600$, join $i=(a,b)$ and $j=(a',b')$ when
$|1+h(a,a')+h(b,b')|^2=1$.

The [finite construction and exact checks](e8_pair.md) give a witness of
size 1338. Here we check a possible approach to the required *upper* bound.

## The precise relaxation

Set $K=1340$. The following necessary conditions for an independent
$K$-set are simultaneously feasible. Use real variables $y_S$ for
$S\subset V$, $|S|\le3$, with repeated subscripts collapsed to a set.

* $y_\varnothing=1$, and $y_S=0$ whenever $S$ contains an edge.
* $\sum_{j\in V}y_{S\cup\{j\}}=K y_S$ for $|S|\le2$.
* For disjoint $I,J$ with $|I|+|J|\le3$, require
  $\sum_{L\subseteq J}(-1)^{|L|}y_{I\cup L}\ge0$.
* With rows and columns indexed by $\varnothing$ and all singletons, put
  $Y_{S,T}=y_{S\cup T}$ and $(Y_i)_{S,T}=y_{\{i\}\cup S\cup T}$.
  Require $Y_i\succeq0$ and $Y-Y_i\succeq0$ for each $i$. This implies
  $Y\succeq0$.

These conditions hold for inclusion probabilities in any random independent
$K$-set. The certificate below rules out proving $\alpha\le1339$ by these
conditions alone. It supplies no independent set of size 1340. It makes no
claim about additional valid inequalities, matrices indexed by pairs, or
other stronger relaxations. Averaging the certificate over any graph
automorphism group preserves feasibility.

## A Gram matrix and its moments

Write $D_a=aa^*-I_2$ and give quaternionic matrix spaces their real
Frobenius inner product. The following vectors have norm one in a real
space of dimension $1+8+8+16+5+5=43$. They are given by

$$
u_i=(1/\sqrt6,\ a/\sqrt{12},\ b/\sqrt{12},
       ab^*/\sqrt{12},\ D_a/\sqrt{24},\ D_b/\sqrt{24}).
$$

The Gram matrix is

$$
M_{ij}=\frac{|1+h(a,a')+h(b,b')|^2-1}{24}.
$$

Indeed $\langle D_a,D_{a'}\rangle=|h(a,a')|^2-2$, and the mixed term
uses $\operatorname{Re}(h(a,a')\overline{h(b,b')})$. All entries of $M$
are in $[0,1]$. To see the lower bound, the four real coordinates of $h$
are integers since $X$ has integral inner products and is closed under
right multiplication by the quaternion basis units. Also $D_a$ ranges
over five pairs of opposite orthogonal axes of squared length 2, each
of the ten values occurring 24 times. In fact, 48 roots are supported
on a single quaternionic coordinate, and the others are
$(q,sq)$ with $s\in\{\pm1,\pm i,\pm j,\pm k\}$ and $q$ one of the eight
signed basis units or the sixteen half-sign quaternions. These are
192 distinct roots by sign parity. Thus $|h|^2\in\{0,2,4\}$, so the
coordinate sum of $h$ is even. The overlap in the numerator before
subtracting one is an odd integer.

Let $S=\sum_{i\in V}u_i u_i^\top$. The three blocks consisting of the
constant coordinate, the next 32 coordinates, and the last ten have
respective squared lengths $1/6,4/6,1/6$ for every $u_i$. On these blocks
$S$ acts by $9600,1200,960$. Indeed the root covariance is $I_8/4$
by permutation and even-sign symmetry. Independence of the two roots
then gives covariance $I_{16}/4$ for $ab^*$, since each coordinate of
each quaternionic product sums four signed products and the coordinate
supports in the tensor product are disjoint. The last block follows
from the axis counts, and all cross terms vanish by independence,
centering and sign symmetry.

In particular, using ordinary matrix powers and writing
$D_{ij}=(|h(a,a')|^2+|h(b,b')|^2-4)/24$,

$$
(M^2)_{ij}=1200M_{ij}+1400-240D_{ij},\quad |D_{ij}|\le1/6,
\quad (M^2)_{ii}=2560,\quad (M^3)_{ii}=16473600 .
$$

## The certificate

Put $p=K/n$ and

$$
\tau=\frac{(K-1)(K-2)}{16473600-3\cdot2560+2}
     =\frac{895791}{8232961}.
$$

Define the auxiliary matrix $B$ on **all** indices by

$$
B_{ij}=\frac{\tau}{K-2} M_{ij}\big((M^2)_{ij}-2M_{ij}\big).
$$

For distinct indices set

$$
y_i=p,\qquad y_{ij}=pB_{ij},\qquad
y_{ijk}=p\tau M_{ij}M_{jk}M_{ki}.
$$

The edge zeros are immediate. For each $i$, the off-diagonal row sum of
$B$ is $\tau(16473600-3\cdot2560+2)/(K-2)=K-1$.
For $i\ne j$, summing the triples over $k\notin\{i,j\}$ gives
$(K-2)y_{ij}$, as required. Since
$1360\le (M^2)_{ij}-2M_{ij}\le2638$,
we have $\tau M_{ij}\le B_{ij}<0.22$. Thus every triple is nonnegative
and bounded by each of its pair entries. The atoms with one inclusion
are at least $p(1-2\cdot0.22)$ and the all-exclusion atom is at least
$1-3p$. The smaller marginals follow by summation.

## Positive semidefiniteness

Fix $i$ and put $v_j=M_{ij}$. First consider only singleton rows $j\ne i$,
dividing all entries by $p$. For $Y_i$ we obtain
$\tau\operatorname{diag}(v)M\operatorname{diag}(v)$ restricted to these
indices plus diagonal entries $B_{ij}-\tau v_j^2\ge0$.

For $Y-Y_i$ the corresponding matrix is the restriction of

$$
B-\tau\operatorname{diag}(v)M\operatorname{diag}(v)
$$

plus diagonal corrections
$1-B_{ij}-\tau(2558/(K-2)-v_j^2)>0$. It remains to prove the displayed
matrix positive semidefinite. For arbitrary real $t_j$ put
$C=\sum_j t_j u_j u_j^\top$, $A=S-2I$. Its quadratic form at $t$,
multiplied by $(K-2)/\tau$, is

$$
\operatorname{tr}(C^2 A)-1338\|C u_i\|^2.
$$

If it is negative, rescale to $\|z\|=1$ for $z=C u_i$. Define

$$
c=u_i^\top A^{-1}u_i
 =\tfrac16(1/9598+4/1198+1/958),\qquad w=A^{-1}u_i/c.
$$

Here $1/c>1337.2$, $|w_0|=1/(\sqrt6\,9598c)<0.057$, and
$\|w\|\ge1$ since $w^\top u_i=1$. Completing the square gives

$$
1338>\operatorname{tr}(C^2 A)=1/c+\|(C-zw^\top)A^{1/2}\|_F^2.
$$

As $A\succeq958I$, this implies $\delta=\|C-zw^\top\|_F<0.03$.
Symmetry of $C$ now yields
$2(\|w\|^2-\langle z,w\rangle^2)=\|zw^\top-wz^\top\|_F^2\le4\delta^2$.
Also $\operatorname{tr} C=6C_{00}$ because the first coordinate of every
$u_j$ is $1/\sqrt6$. Taking the Frobenius inner product of $zw^\top-C$
with $I-6e_0e_0^\top$ gives
$|\langle z,w\rangle-6z_0w_0|\le\sqrt{67}\delta$. Consequently

$$
1\le\|w\|^2\le(\sqrt{67}\cdot0.03+6\cdot0.057)^2+2(0.03)^2<1,
$$

a contradiction.

Finally append the empty row and column. In a Gram representation of
the restricted $Y_i/p$ use the sum of the representing vectors divided
by $K-1$. The row sums are $(K-1)B_{ij}$, giving the required entries
and squared norm one. For $(Y-Y_i)/p$ divide the sum by $K$. The row
sums are $K(1-B_{ij})$, giving squared norm $(n-K)/K$. The remaining
singleton row $i$ duplicates the empty row in the first matrix and is
zero in the second. This proves all stated constraints.
