# A genuine frozen same-layer table avoiding a prescribed prime window

This tests whether an individual true layer must put a positive
fraction of its denominator witnesses in the prime range convenient
for counting. For any fixed \(0<\gamma<\Gamma\), there are pure-cube
supports of size \(K\) and height polynomial in \(K\) with an actual
same-layer cross table of size \(\asymp K\) by \(\asymp K\) having the
following properties.

- Every cell is an exact eight-distinct frozen row in the strict
  large first-gap and large-support regime for some fixed \(\varepsilon>0\).
- A fixed positive fraction of the cells simultaneously have no
  factor of the unreduced leading cubic coefficient in
  \([K^\gamma,K^\Gamma]\), and have a genuine prime in the reduced
  secant denominator above \(K^\Gamma\). These witnessing primes can
  be required to be above any additional prescribed fixed power of
  \(K\). Each chosen prime divides the leading coefficient of only
  one cell in the entire cross table.
- The eighth energy of the entire support is \(O(K^4)\).

This supplies an obstruction on actual integer data, including the
frozen inequalities and a growing first gap. The table size is
linear per side, so it leaves open additional restrictions specific
to almost quadratic layers carrying near-sixth-power energy.

## Two affine families of the same nonzero pure-cube level

Choose \((a_i,b_i,k_i)=(23,9,6),(20,11,8)\). Put
\(d_i=k_i a_i^2\), \(e_i=-k_i b_i^2\), and \(g_i=d_i+e_i\).
For parameter \(z\) let the two positive entries of block \(i\) be
\[
 x_i=b_i z+d_i/2,\qquad y_i=a_i z+e_i/2,
\]
and the two negative entries be
\[
 u_i=b_i z-d_i/2,\qquad v_i=a_i z-e_i/2.
\]
The entries are positive integers for large integral \(z\). In the
matching \((u_i,x_i),(v_i,y_i)\), the widths are \(d_i,e_i\) and the
quadratic midpoint contribution is
\(d_i(2b_i z)^2+e_i(2a_i z)^2=0\). Thus the signed sum of cubes is
\((d_i^3+e_i^3)/4\), which is the same nonzero integer for both
families. Explicitly,
\[
 (d_1,e_1,g_1)=(3174,-486,2688),\quad
 (d_2,e_2,g_2)=(3200,-968,2232),\quad t=7965240192.
\]
One seed identity is \(23^6-9^6=4^3\cdot2304757\) and
\(20^6-11^6=3^3\cdot2304757\).

For the same block use the **other** matching
\((v_i,x_i),(u_i,y_i)\). Its widths are
\((b_i-a_i)z+g_i/2\) and \(-(b_i-a_i)z+g_i/2\). Its labels for the
[same-layer secant identity](same-layer-prime-palettes-by-three-blocks.md)
are
\[
 B_i(z)=3g_i(b_i-a_i)^2 z^2+g_i^3/4,
 \qquad R_i(z)=\sum_{\text{two chords}}(\text{width})^2(\text{endpoint sum}).
\]
In particular \(R_i\) is an odd polynomial with nonzero cubic
coefficient \(2(a_i+b_i)(b_i-a_i)^2\) and it is strictly positive
on the positive tail. Pair a first-family block at \(j\) with a
second-family block at \(l\). Its ordered original source can be
taken as \((v_1(j),u_1(j),x_2(l),y_2(l))\) and target as
\((x_1(j),y_1(j),v_2(l),u_2(l))\). The actual cubic leading coefficient
for this matching is \(B_1(j)-B_2(l)\), and its secant parameter is
\[
 \frac12-\frac{3(R_1(j)+R_2(l))}{2(B_1(j)-B_2(l))}.             \tag{1}
\]

## Frozen guards and polynomial height

All cross-slot input coincidences are proper polynomial conditions
on \((j,l)\). For cross two-slot guards, distinguish the distribution
of the two slots between families. If a pair uses both positions
from the same family, the raw pair sums, square sums, and cube sums
on opposite sides differ respectively by a nonzero constant, a
nonzero linear polynomial, and \(\pm t\). Pairs in different families
have different variables, and a mixed pair depends nontrivially on
both. In a comparison of two mixed pairs, matching leading
terms forces the same slope in each independent variable. For
squares or cubes, the next coefficient is different in each such
variable because the offsets are different. For raw sums one must
also check cancellation of the two constant offsets after slope
matching. Their four possible differences are
\(-3174+3200\), \(-3174-968\), \(486+3200\), and \(486-968\),
all nonzero. This proves every prohibited pair equality is proper.
The signed full raw gap of the reconstructed row is nonzero, of
absolute value \(g_1-g_2=456\).

Choose \(n\) independent uniform integer parameters in \([N,2N]\)
for each family, where \(N=\lceil n^A\rceil\) and \(A\) is a large
fixed constant chosen below. Restrict to outcomes where all input
values from distinct parameters or distinct forms are different.
Impose all frozen guards and \(B_1(j)\ne B_2(l)\) at every cross
cell. These conditions cost only probability \(O(n^2/N)\), by the
root bound for fixed-degree nonzero polynomials on the product
interval. Scale all input values by the smallest power of two
\(H\ge N\). Then \(K=8n\), \(M\asymp N^2\), the absolute first
gap is \(456H\), and scaling leaves (1) and its denominator
unchanged. The scaling multiplies the unreduced coefficient by
\(H^3\), so adds no odd prime to it. Take any fixed
\(\varepsilon\) with \(0<\varepsilon<2/A\).
Both strict thresholds \(M^{\varepsilon/4}<K,456H\) hold for large
\(n\). Once frozen guards hold, this is precisely the large-support
and large-gap parameter regime of the assigned statement.

## Local densities at each prime and a whole avoided window

The equation \(B_1(j)=B_2(l)\) is a diagonal affine conic with
nonzero quadratic coefficients and nonzero constant term, because
\(g_1\ne g_2\) are both positive. Outside a fixed finite set of
primes its projective closure is smooth and geometrically
irreducible. Its affine point count is \(p+O(1)\). For example,
the count follows by reducing to the elementary quadratic character
sum for \(x^2-c\) with \(c\ne0\), which itself follows by factoring
\(x^2-y^2=c\). The conic does not divide \(R_1(j)+R_2(l)\), even
over the algebraic closure at those primes. Its invariance under
\(j\mapsto-j\), and oddness of \(R_1\), would otherwise imply that
it divides the nonzero univariate polynomial \(2R_1(j)\). Bézout
therefore removes at most six points where \(R_1(j)+R_2(l)=0\).
Write \(\delta_p\) for the conic density, and \(\delta'_p\) for
the density with that additional zero excluded. Both are
\(p^{-1}+O(p^{-2})\). For \(p>3\) the second condition ensures that
\(p\) survives in the reduced denominator of (1).

Use the medium primes \(q\in[n^{\gamma/2},n^{\Gamma+1}]\), covering
the requested window since \(K=8n\). Use high primes
\(p\in[n^L,n^{L+1}]\) for a fixed \(L>\max(4,\Gamma+2)\), increased
to exceed any other prescribed exponent. The classical Chebyshev
bounds, summed on intervals with a suitably large fixed ratio of
endpoints, give a uniform bound \(\sum_q\delta_q\le\Lambda\) and
a fixed positive lower bound for \(\sum_p\delta'_p\) as \(n\to\infty\).
The latter lower bound uses both an upper and a lower bound for
\(\pi(x)\) up to constant factors, so no assumption on Riemann
zeros is needed.

Fix one high prime. Apply odd-order Bonferroni to the event that
no medium prime divides \(B_1(j)-B_2(l)\), retaining at every
stage the high prime condition and its numerator unit. Under
uniform residue choices the Chinese remainder theorem gives
exact products \(\delta'_p\prod_{q\in S}\delta_q\) for each test
set \(S\). Choose the odd truncation order \(k\) depending only
on \(\Lambda\), so that \(\sum_{i>k}\Lambda^i/i!\) is less than
half a uniform lower bound for \(\prod_q(1-\delta_q)\); such a
positive lower bound is \(e^{-2\Lambda}\) for all large \(n\).
Choose \(A>L+1+k(\Gamma+1)+2\). Every modulus in a tested product
is then \(o(N)\). Each residue-pair density is preserved with
relative error \(O(m/N)\) for product modulus \(m\) by the actual
uniform interval choices. Summing these errors costs
\(o(1)\delta'_p\), since the sum of elementary symmetric products
through order \(k\) is bounded by \(e^\Lambda\).
It follows that the probability of the high-prime event **and**
of no medium prime factor exceeds \(c\delta'_p\), uniformly in
the chosen high prime.

Sum this lower bound over high primes. Each cell with nonzero
coefficient \(B_1(j)-B_2(l)\) can be counted at most \(O(A/L)\)
times because its unscaled coefficient has size \(O(N^2)\).
A zero coefficient cannot pass the medium-avoidance test.
The expected number of cells meeting both requirements is
therefore \(\gg n^2\).

## Cell privacy and a whole-support energy check

For two different cells, conditional on any common parameter, a
chosen high prime divides both coefficients with probability
\(O(p^{-2})\). For each of the two independent parameters this
uses the at most two roots of the appropriate nonconstant
quadratic and the bound \(p\ll N\). For disjoint cells use
independence directly. A union bound over all pairs of cells and
all high primes is \(O(n^4\sum_{m\ge n^L}m^{-2})=o(1)\).
So with probability \(1-o(1)\) every high prime divides the
coefficient in at most one cell of this table. This is stronger
than privacy only at one selected endpoint.

Finally, regard each choice of eight slots from the entire
unscaled support as an identity in the independent sampled
parameters. There are \((8n)^8\) choices. When any parameter
appears with a nonconstant coefficient polynomial, conditioning
on all other parameters bounds the exact equality probability
by \(3/(N+1)\). If all coefficient polynomials are constant but
the total constant is nonzero, the equality cannot hold.
Taking \(A>10\) makes the total probability of any non-identity
collision \(o(1)\). In an identity, every participating parameter
occupies at least two slots, since the cube of one nonconstant
affine form is not constant. Therefore at most four parameters
participate, giving only \(O(n^4)\) possible identities. The common
scale \(H\) does not change pure-cube energy.

All the high-probability conditions can be imposed at once.
Deleting their exceptional outcomes changes the expected number
of qualifying cells by at most \(o(n^2)\). Thus some outcome
realizes all conditions and at least \(c n^2\) qualifying cells.
The same table then has \(\gg n\) vertices on either side with
\(\gg n\) distinct private high-prime witnesses. The fixed exponent
\(A\) and the first-gap exponent depend on the prescribed windows.

The obstruction rules out a proof that forces annular prime
coverage or prime reuse from the same-layer labels and frozen
guards alone, even with polynomial height and a growing raw gap.
It does not rule out such a conclusion on a family whose total
count is already larger than the fifth-power budget. To use the
diversity theorem for that goal, the next estimate must account
for the joint distribution of the many genuinely thick layers.
