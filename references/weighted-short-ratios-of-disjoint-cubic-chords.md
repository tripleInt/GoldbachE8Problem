# Weighted short ratio counts for genuine cubic collisions

Private working note, 4 December 2026. The Schur and divisor arguments below strengthen the counting half of §§6.5–6.6 and 19.2 of the updated guide. The signed-width diagonal argument in §3 was supplied by the parallel Sol calculation. All estimates here are paper arguments. Coverage of a positive fraction of arbitrary near-extremal cores remains open.

Write \(F(x)=x^3+\lambda x\) on its positive injective tail, \(A\subset[1,O_F(M)]\cap\mathbb Z\), and \(K=|A|\). Write \(D\) for a fresh adjustable factor \(C_{F,\eta}M^\eta\), resplitting its exponent after any bounded number of uses. All integer labels below have polynomial height. A balanced block \(e=(a,b;c,d)\) has discrepancy \(t=F(a)+F(b)-F(c)-F(d)\). Read the complementary block backwards, so it has the same discrepancy. Restrict throughout to clean blocks when calling a nonzero chord bound. At most constantly many orderings or sign choices are involved.

## 1. Arbitrary adaptive ratio tables cost their square root

For each integer \(t\), let \(f_t,g_t\) be arbitrary nonnegative functions on positive integers of height at most \(H=M^{O_F(1)}\). They can contain the full actual multiplicities of different blocks. For a nonzero positive rational \(q\) put

\[
C_t(q)=\sum_{n/m=q} f_t(n)g_t(m).
\]

Then

\[
\sum_q C_t(q)^2
\le D\|f_t\|_2^2\|g_t\|_2^2.
\tag{1}
\]

Indeed, the relation \(nm'=n'm\) allows exchange of the two denominator variables, without changing the weight \(f_t(n)f_t(n')g_t(m)g_t(m')\). This gives the mixed multiplicative convolution identity directly:

\[
\sum_q C_t(q)^2
=\sum_{u}\left(\sum_{nm=u} f_t(n)g_t(m)\right)^2
\le \max_{u\le H^2}d(u)\left(\sum_n f_t(n)^2\right)\left(\sum_m g_t(m)^2\right).
\]

Thus for arbitrary \(t\)-dependent sets \(L_t\) of positive rational numbers,

\[
\sum_t\sum_{q\in L_t} C_t(q)
\le D\sum_t |L_t|^{1/2}\|f_t\|_2\|g_t\|_2 .
\tag{2}
\]

There is no bound on the heights of entries in a menu. Ratios are counted with all the actual ordered endpoint incidences. Signs only require finitely many branches.

For the special kernel \((n/g)(m/g)\le R\), \(g=\gcd(n,m)\), even the counting logarithm can be omitted before absorbing \(D\). For \(w(n)=n^{-1/2}\), writing \(m=nr/s\) in lowest terms,

\[
\sum_{m}1_{(n/g)(m/g)\le R}\frac{w(m)}{w(n)}
\le\sum_{s\mid n}\sum_{r\le R/s}\sqrt{s/r}\le 2d(n)\sqrt R .
\]

Symmetry gives the same column estimate, so the weighted Schur test gives an operator norm \(D\sqrt R\). The exponent is sharp for unrestricted label sets. On \(1\le n,m\le L\), all pairs have cost at most \(L^2\), and the corresponding matrix has norm \(L\). For an arbitrary rational table one also cannot improve the exponent \(1/2\) uniformly, since all quotients of this same interval occupy at most \(L^2\) entries.

## 2. Improved four-factor cost on the five actual eight-tuples

Take \(n=|Z(e)|=|(a-c)(a-d)(b-c)(b-d)|\ne0\). For fixed \(t,n\), the four differences can be read off from a bounded signed divisor splitting. With them fixed, a common input translation satisfies a nonconstant polynomial of degree at most two, as in the guide §6.5. Hence \(f_t(n)\ll D\) and \(\sum_{t,n}f_t(n)^2\ll DK^4\). Equations (1)–(2) give

\[
N_{Z,\,rs\le R}\ll DK^4\sqrt R.
\tag{3}
\]

In particular, where the old guide used \(rs\) inside its minimum cost, it can use \(\sqrt{rs}\). Reduce each positive ratio to \(r/s\). The fifth-power branch is \(rs\le K^2\). A first improvement of size \(K^\delta\) costs \(rs\le K^{4-2\delta}\). Arbitrary menus of \(J\) ratios at each \(t\) have cost \(DK^4\sqrt J\). The maps from the ordinary marked rectangle or from each of the four bridge eight-tuples have the same inverse multiplicities as in §19.2. Thus the analogous bounds are \(DK^4\sqrt R\) for ordinary rectangles and \(DK^6\sqrt R\) for the full nine-cell markings. The number of choices of the ordinary or bridge reading and the balanced partition is constant.

## 3. A single genuine cross gap can be used instead of all four

Use any selected \(a-c\) in each block. With the full support, a simple earlier estimate is \(\sum_{t,n} f_t(n)^2\ll DK^2E_+(A)\), since for signed \(n=a-c\) actual completion at fixed \(t\) costs \(D r_{A-A}(n)\) and the total at that width costs \(K^2r_{A-A}(n)\). The following stronger localized estimate removes the raw-energy loss.

Let \(U,V\) be arbitrary sets of ordered nonzero chords \((x+n,x)\) of the positive monotone integer tail. Put \(h(n,x)=F(x+n)-F(x)\). For \(e\in U,e'\in V\) record \(t=h(e)+h(e')\) and the signed width \(n\) of \(e\); write \(f_t(n)\) for these multiplicities. Then

\[
\sum_{t,n} f_t(n)^2\ll D\big(|V|^2+|U||V|\big).
\tag{4}
\]

For an ordered pair of complementary chords in \(V\) with different output differences, their discrepancy \(s\ne0\) forces the two marked chords of equal width to satisfy

\[
 s=h(n,x)-h(n,y)=3n(x-y)(x+y+n).
\]

The three nonzero signed integer factors can be enumerated at divisor cost, and determine \(n,x,y\) up to a bounded ambiguity. If the complementary outputs agree, they determine one another up to \(D\) choices because a fixed nonzero cubic difference has divisor-many actual preimages. On the marked side \(s=0\) forces \(x=y\), since \(n\ne0\) and \(x+y+n=(x+n)+y>0\). This proves (4). Passing to absolute widths can at most double the second moment. Restricting records, for example to avoid coinciding endpoints, preserves the bound.

Taking \(U,V\) to consist of all actual nonzero chords gives \(\sum f_t^2\ll DK^4\) with no extra hypothesis. Consequently the whole conclusion (3) applies to the ratio of *one* cross gap in one block to *one* cross gap in the other. Any two vertex-disjoint edges of the cross-side \(K_{4,4}\) on the eight roots can be placed in opposite balanced blocks. Thus all 72 unordered pairs of disjoint cross gaps can be tried, in each main or bridge reading. With a chord family of size \(m\) in both slots, the corresponding factor \(K^4\) in (3) is \(m^2\). This restricted conclusion uses (4), not global raw energy.

For any \(t\), affine translations of signed width labels by an arbitrary common prescribed integer of polynomial height preserve the second-moment estimate (and so do separate shifts on the two lists). Split by sign, then take absolute values. A zero label can be handled as its singleton equality branch when both are zero, or omitted when a ratio is tested.

## 4. Quadratic factors and the product of two matched gaps

One may also choose \(n=a^2+ac+c^2+\lambda\), the quadratic factor of a marked chord. On a sufficiently large positive tail \(n>0\), and fixed \(n\) permits \(D\) ordered pairs by the positive Eisenstein norm \(n-\lambda\). At fixed \(t,n\), the remaining nonzero chord likewise has at most \(D\) choices. Hence \(\sum f_t^2\ll DK^4\). The counting bound (3) applies even if the two sides use different label types with these same second-moment bounds.

Another label is \(n=|uv|\), where \(u=a-c,v=b-d\) are a full disjoint matching of the two sides of a single balanced block. A fixed \(n\ne0\) permits \(D\) choices of \((u,v)\). The equation

\[
3u(2c+u)^2+3v(2d+v)^2
=4t-u^3-v^3-4\lambda(u+v)
\]

has \(D\) solutions for fixed \((t,u,v)\) with nonzero right side, by the bounded-height uniform binary norm estimate (including indefinite and split forms) recorded in `affine-collision-pell-fibres.md`. For the zero-right-side branch and \(t\ne0\), \(G(u)+G(v)=4t\), \(G(X)=X^3+4\lambda X\), has at most \(D\) solutions \((u,v)\): \(u+v\mid4t\), and the sum and product determine the pair. Each of these exceptional displacements gives at most \(2K\) blocks by fixing one endpoint. Hence, for \(t\ne0\),

\[
\sum_{t,n}f_t(n)^2
\ll D\big(K^4+K^2|2F(A)-2F(A)|\big).
\]

The summation in this display is restricted to nonzero discrepancies. On the shared compressed core the right side is \(DK^{4+\tau}\). Such product labels can be included at a \(K^\tau\) loss, or a geometric mean loss if paired with a stronger label. The input to this branch is the actual core, with its known small output difference set.

## 5. Stress tests and remaining inverse problem

In the guide's exact integer Mahler row (7.3) with parameter \(u=n\), one available cross gap is (1) from its constant slots \(2,3\), and the vertex-disjoint gap \(3U(n)-3V(n)=9n\) gives ratio product \(9n\). The row is contained in the new singleton criterion at the fifth-power scale. The guide proves this same row escapes all of its 36 old tests.

The dependence on mass cannot be discarded. Keep only the \(n\) filler squares and substitute \(u=n^5\) in the same Mahler row instead. All three same-type ratio tests in §§3–4 now escape the first-saving threshold \(K^4\) along this one frozen row. For an exact check, let \(p_{ij}(u)=x_i(u)-y_j(u)\), \(q_{ij}(u)=x_i(u)^2+x_i(u)y_j(u)+y_j(u)^2\). For the 72 unordered vertex-disjoint pairs of single edges, the minimum of \(|f(3)g(4)-f(4)g(3)|\) is 6 for the \(p\)-labels and 175226607 for the \(q\)-labels. For the 72 unordered complementary pairs of matching products \(p_{ij}p_{kl}\) the minimum is 57294. These minima are computed by the following finite loop, using the four explicit slots of (7.3) and only integer operations:

```text
For each of the 24 permutations pi of the four right slots:
  For each unordered division of the four left slots into two pairs:
    f = product of p[i,pi(i)] over the first pair
    g = product of p[i,pi(i)] over the second pair
    record abs(f(3)g(4) - f(4)g(3)) for the matching-product minimum
For each unordered pair of edges (i,j),(k,l) with i!=k and j!=l:
  record the determinant for the two p labels and for the two q labels
```

Thus every one of those rational functions is nonconstant. After taking its polynomial gcd over \(\mathbb Q[u]\) and clearing fixed denominators, the specialized common divisor divides a fixed nonzero resultant or Bézout constant. Consequently the product of the reduced absolute numerator and denominator is \(\gg u=n^5\) in every case. The old window and four-factor lower bounds persist under substitution. Here \(K=n+O(1)\), \(M\ll n^{20}\), and the row is frozen for all sufficiently large \(n\). No assertion is made for every mixed-type comparison or for arbitrary translated tests on this example. This family produces selected rows, and does not provide a high-energy counterexample.

For main rectangle mass \(K^{6-a}\), \(a=12\Delta+3\tau\), a fraction \(K^{-\mu}\) inside a menu of \(K^{4-2\delta}\) singleton-gap or four-factor ratios would yield the desired contradiction if \(\delta>a+\mu\), after allocating the height losses. The bridge threshold is the same with \(a=38\Delta+15\tau\) for full nine-cell weight.

## 6. The four-factor product obeys a sharper homogeneous progression bound

Let \(\mathcal Z\) be all nonzero absolute four-factor labels on polynomial-height integer roots. Uniformly in positive \(q,L\) of polynomial height,

\[
\#\bigl(\mathcal Z\cap q[1,L]\bigr)\ll D L^{3/4}.
\tag{5}
\]

An actual label is \(|d_1d_2d_3d_4|\), where \(d_1=a-c,d_2=a-d,d_3=b-c,d_4=b-d\) satisfy \(d_1+d_4=d_2+d_3\). If \(q\) divides the product, distribute its prime powers over the four factors to obtain \(q_i\mid |d_i|\), \(\prod q_i=q\), in at most \(D\) ways. Write \(d_i=q_i u_i\), \(\prod|u_i|\le L\). Dyadically restrict each \(|u_i|\in[U_i,2U_i)\), so \(\prod U_i\le L\). Once the three \(u_i\)'s with smallest \(U_i\) are chosen, their signed linear relation determines the fourth, since its coefficient \(\pm q_i\) is nonzero. Their number is \(O(L^{3/4})\) for each box. The number of boxes is absorbed in \(D\). This counts actual relative configurations and hence also the number of different labels.

For any label set with \(\#(\mathcal L\cap q[1,L])\le DL^\alpha\) and fixed-discrepancy multiplicity at most \(D\), one obtains the **one-sided** improvement

\[
N_{\min(r,s)\le H}\ll DK^4 H^\alpha.
\tag{6}
\]

If \(r\le H\), fix the denominator block with label \(m\). Then \(s\mid m\), and each admissible numerator label is in \((m/s)[1,H]\). Apply progression sparsity, then the fixed-discrepancy multiplicity. When \(s\le H\) fix the opposite block. Thus there is no bound required on the larger reduced component. In particular (6) with (5) gives \(DK^4H^{3/4}\) for four-factor labels, and \(DK^4R^{3/8}\) at reduced product \(rs\le R\). The fifth-power test allows \(\min(r,s)\le K^{4/3}\) or \(rs\le K^{8/3}\); the first-saving test allows \(\min(r,s)\le K^{8/3-4\delta/3}\) or \(rs\le K^{16/3-8\delta/3}\). Use the unchanged inverse weights for the main and four bridge readings.

The product-height conclusion works with only a summed second-moment bound on the discrepancy/label fibers. For any \(\alpha>0\), Schur weighting \(w(n)=n^{-\alpha/2}\) gives a row sum \(\ll D R^{\alpha/2}\). Indeed, fixing \(s\mid n\) and writing \(m=(n/s)r\), dyadic summation and the homogeneous progression bound give

\[
\sum_{r\le R/s:\, (n/s)r\in\mathcal L}(s/r)^{\alpha/2}
\ll Ds^{\alpha/2}(R/s)^{\alpha/2}.
\]

Signed output differences \(n=|F(a)-F(c)|\) have \(\alpha=2/3\) by the homogeneous case of [the cubic difference progression estimate](cubic-differences-in-short-offset-multiple-blocks.md). At fixed \(t,n\), the two nonzero output chords are determined up to \(D\) representations. Thus their one-sided and product-height costs are \(DK^4 H^{2/3}\) and \(DK^4R^{1/3}\), respectively.

For single raw widths, (4) by itself proves the unconditional one-sided bound \(DK^5\sqrt H\) for \(1\le H\le K^2\). First omit all blocks whose discrepancy/width fiber has multiplicity exceeding \(U=K/\sqrt H\). They are at most \(DK^4/U\) blocks by (4), with at most \(DK^2\) complementary clean blocks each by the nonzero cubic-chord bound. On the remaining records the one-sided argument with \(\alpha=1\) pays at most \(DK^4HU\). Sum the two terms. The bound concerns the smaller component of the reduced ratio, and is independent of the larger one.

## 7. A variable-coefficient frozen row escaping every mixed one-sided label

The constant slots of the original Mahler row have gap \(1\), which makes its one-sided singleton-width test inexpensive irrespective of reparameterization. The following modification removes this exception. Use the guide's \(U(u)=9u^4,V(u)=9u^4-3u,W(u)=9u^3-1\), let \(p=u+7,\ q=u^2+13\), and take

\[
(pU(u),qV(u+1),qW(u+1),q;\
  qU(u+1),pV(u),pW(u),p).
\tag{7}
\]

The two four-cube sums agree because each copy of \(U^3-V^3-W^3=1\) is multiplied by its corresponding cube \(p^3\) or \(q^3\). The finite checks below ensure the eight roots, every forbidden cross pair moment of degree \(1,2,3\), and the total first-moment gap are nondegenerate for all sufficiently large \(u\).

Take all 36 balanced splits. On each block allow the seven types consisting of one cross gap, its quadratic factor, the output difference of that cross pair, a two-gap perfect matching product, the four-gap product \(Z\), a three-vertex Vandermonde, or the six-gap four-vertex Vandermonde \(V_4\). All possible edges, matchings and triples in each block are allowed. Even mixing the two types across the two blocks, each reduced label ratio has **both numerator and denominator** of magnitude \(\gg u\). For two width labels both have magnitude \(\gg u^2\), for two triangle labels \(\gg u^9\), and for two \(V_4\) labels \(\gg u^{22}\). The input and output normalized-span products have lower bounds \(\gg u^{11}\) and \(\gg u^{33}\), respectively.

The [finite polynomial verifier](check-variable-mahler-ratios.py) constructs the slots, the guard polynomials, all the labels in every split, and computes these lower bounds. It forms the polynomials over \(\mathbb Z[u]\), checks that their leading coefficients survive modulo the prime 10007, and computes the degrees of their common divisors modulo that prime by Euclid. Such a degree upper-bounds the rational polynomial gcd degree, since all leading coefficients in each tested polynomial survive. Hence \(\deg f-\deg\gcd_{\mathbb F_{10007}}(f,g)\) lower-bounds the degree of its reduced numerator over \(\mathbb Q[u]\). The same argument applies to the gcd of the three differences in a single normalized-span computation, since the diameter bounds every absolute difference. After specializing \(u\) to positive integers, bounded extra cancellation follows from Bézout for the finitely many coprime quotients. Taking minima over both sides and the 28 unordered type choices gives the lower bound \(1\) for the smaller reduced degree; the complete table is printed by the script.

Set \(u=n^{10}\), and adjoin \(n\) filler squares \(1,4,\ldots,n^2\). For all sufficiently large \(n\), \(K=n+8\), \(M\ll n^{60}\le K^{61}\), and raw additive energy is \(\ll DK^2\) by divisor factorization for the square differences and adding eight points via the Fourier \(L^4\) triangle inequality. The single frozen row escapes every one-sided threshold \(\min(r,s)\le K^4\) above, the strengthened product tests, and both ordinary span tests. It supplies no high-energy mass. This shows precisely why the strengthened chart lists still require a global argument involving the shared core.

## 8. Scope of the coverage statement

The bounds in §§1–6 permit more tests per actual collision, larger exact factor costs, and the full actual multiplicities. Establishing a power-saving lower coverage mass in the arbitrary shared near-sixth-power core, or an alternative contradiction on all its escaping records, is still required for an unconditional saving.
