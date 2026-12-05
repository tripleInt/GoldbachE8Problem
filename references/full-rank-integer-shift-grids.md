# Arbitrarily large finite full-rank grids at a genuine cubic shift

For every fixed positive integer \(r\), there are positive integer row anchors \(a_i\), column anchors \(b_j\), and companions \(u_{ij},v_{ij}\), with \(1\le i,j\le r\), such that
\[
 v_{ij}^3-u_{ij}^3=b_j^3-a_i^3+d,\qquad d=(2L)^3-L^3
\]
for some positive integer \(L\). Every chord is positive, all companion endpoints are distinct across cells, and all square minors of both companion-cube matrices are nonzero. The two chords in each cell can be separated in output positions by an arbitrarily large multiple of their output lengths. One can also realize the shift by two further chords in the same output band with a common lower endpoint. Thus excluding a bounded complete grid of exact, full-rank witnesses is unavailable as a general counting step. The construction is for finite patterns and gives no asymptotic excess over the fifth-power bound.

## An integral seed and its shift

Start from \((z,w)=(4,5)\) and iterate the integer matrix
\[
 (z,w)\mapsto(3z+2w,4z+3w).
\]
It preserves \(2z^2-w^2=7\), and preserves even \(z\) and odd \(w\). Set
\[
 A=(z-2)/2,\qquad B=(z+2)/2,\qquad a=(w-1)/2,\qquad b=(w+1)/2 .
\]
The two widths are \(2\) and \(1\), and the centered difference identity gives
\[
 4\bigl((B^3-A^3)-(b^3-a^3)\bigr)
 =3(2z^2-w^2)+7=28 .
\]
After one iteration the endpoints are \((A,B,a,b)=(10,12,15,16)\). Use iterations whose indices return to this one modulo the order of the matrix in \(\mathrm{GL}_2(\mathbb Z/(2\cdot25\cdot7\cdot11)\mathbb Z)\). All four endpoints then keep their residues modulo \(25,7,11\). Meanwhile \(w/z\to\sqrt2\), so the two intervals become far apart. Their output lengths are asymptotic, since their difference is always \(7\).

## Finding many rational points near each seed

For a rational point \((P,Q)\) with \(P^3-Q^3=s\ne0\), the usual Weierstrass coordinates are
\[
 x=\frac{12s}{P-Q},\qquad y=\frac{36s(P+Q)}{P-Q},\qquad
 y^2=x^3-432s^2 .
\]
The inverse is obtained from \(P-Q=12s/x\) and \(P+Q=y/(3x)\).
If both coordinates are units at a prime \(p>3\) and \(P+Q\equiv0\bmod p\), the point has infinite order. Clear the rational denominators by multiplying both coordinates by an integer prime to \(p\). The equation becomes integral and the corresponding curves are isomorphic by scaling. In the displayed integral Mordell model \(p\nmid x\) and \(p\mid y\). The \(x\)-coordinate of twice this point is \(9x^4/(4y^2)-2x\), which has negative \(p\)-adic valuation. Torsion points on the integral short Weierstrass model have integral coordinates, so the point is nontorsion. [Milne, Theorem 5.1 and the duplication criterion](https://www.jmilne.org/math/Books/EC2.pdf#page=70)

Put \(d_2=A^3-a^3\) and \(d_1=B^3-b^3\), so \(d_1-d_2=7\). For the first curve, divide the seed coordinates \((A,a)\) by \(5\). They are \(2,3\bmod5\) and give the previous criterion at 5, which transfers to the undivided curve by scaling. The second seed \((B,b)\) satisfies the criterion at 7. Both corresponding rational groups therefore contain infinite cyclic subgroups.

For an infinite-order point on an elliptic curve, infinitely many rational multiples return to each prescribed neighborhood of that point in \(E(\mathbb R)\times E(\mathbb Q_{11})\). Both groups are compact, since the curve is projective, and subtraction of two nearby multiples gives return to the identity. The infinitely many multiples are distinct as rational points. Hence one can choose arbitrary fixed numbers of rational pairs
\[
 A_i^3-a_i^3=d_2,\qquad B_j^3-b_j^3=d_1
\]
as close to their respective seeds as desired in the real topology, and with \(A_i\equiv10\bmod11\), \(B_j\equiv12\bmod11\). Each source coordinate has infinitely many possible values since the other coordinate is determined by it on the positive branch.

At cell \((i,j)\), the seed pair \((B_j,A_i)\) is a rational point on the curve at level \(s_{ij}=b_j^3-a_i^3+7\). Both seed values are 11-adic units with sum zero modulo 11. Hence this curve also has a rational point of infinite order. Its real locus is connected: the real Weierstrass cubic \(x^3-432s_{ij}^2\) has one real root, and the smooth real projective curve is a circle group. An infinite cyclic subgroup of a circle group is dense. Each cell therefore has infinitely many rational companion pairs in any chosen positive real arc on its curve.

The original Pell step can be taken sufficiently large relative to \(r\) and any prescribed separation factor. Vary each source coordinate in a small fixed neighborhood of its seed. For each cell choose a separate companion window in a fixed small proportional interval around \(A\), all to the left of the source window near \(a\). The width of the positive companion solving \(v^3-u^3=s_{ij}\) is bounded on these windows by an absolute constant, since \(u\asymp A\) and \(s_{ij}\asymp A^2\). The windows can be mutually separated by distances of order \(A/r^2\). The companion chords can thus be placed arbitrarily far apart in output positions compared with their output lengths, and far from the source window as well. All companion and source endpoints are positive. The rational roots \(1,2\), witnessing the common shift \(7\), are also separate from those windows.

The shift can also be witnessed by a common-endpoint star in the same output band. On the curve at level \(7\), the point for the raw coordinates \((2,1)\) has Weierstrass coordinates \((84,756)\). Its second and third multiples are \((28,28)\) and \((57,-405)\), by the tangent and chord formulas. Doubling the third point gives an \(x\)-coordinate of negative \(5\)-adic valuation, so this is an infinite-order point. Therefore positive rational pairs \(Y_1>Y_2\) with \(Y_1^3-Y_2^3=7\) occur in any prescribed open part of the positive real branch. Choose \(Y_2\) near \(4A/5\), away from the existing windows. Let \(U=b^3-a^3\) denote the original large seed increment, of order \(A^2\). Pick a positive rational \(X<Y_2\) near the real solution of \(Y_2^3-X^3=U\). The two chords \((X,Y_1),(X,Y_2)\) then have output lengths as close as desired to \(U+7,U\). The original windows can all be restricted to one band of ratio less than two, containing these two further chords. Their output-length difference is exactly \(7\), and their two upper endpoints give its smaller-scale witness.

## Enforcing full rank and the guards

Choose the source points generically from their infinite sets of available coordinates. Any equality between the \(b_j^3-a_i^3\) of two distinct cells is a nonzero polynomial in the independent varying sources, so all these outputs can be taken distinct. The same choice can make all positive widths \(b_j-a_i\) distinct and all cofactors \(b_j^2+b_ja_i+a_i^2\) distinct. Nonzero polynomial constraints over a product of infinite subsets of the line cannot all fail, by the elementary polynomial zero count.

For each cell the cube \(u_{ij}^3\) has infinitely many allowed values. The variables for different cells are independent. Any fixed square minor of the lower companion matrix is a nonzero polynomial in those variables. The corresponding minor for the upper companion matrix is also nonzero as a polynomial, with the same leading homogeneous term, since \(v_{ij}^3=u_{ij}^3+s_{ij}\). Avoiding their product makes every square minor nonzero. All companion endpoints are distinct by the chosen real windows and the two disjoint endpoint neighborhoods within each window may be tightened if needed.

More generally, for any fixed degree \(b\), put \(N_b=\binom{b+2}{2}\). On any \(N_b\) chosen cells consider the evaluation matrix of all monomials in the two selected factors of total degree at most \(b\). In the first chord choose either width or cofactor; they are separately distinct across cells. In the second choose width or cofactor; each can vary over an infinite set independently by cell. The evaluation determinant is a nonzero polynomial in these second-factor values. In its expansion assign \(b-j+1\) specified rows to columns of second-factor degree \(j\), for each \(0\le j\le b\). The coefficient of the resulting monomial is up to sign a product of nonzero Vandermonde determinants in the first-factor values within the groups. Both choices of varying second factor can be treated together, since for fixed cell level cofactor equals the prescribed output divided by its width. The constraints are finitely many nonzero rational functions of the independent widths. Thus every factor-pair projection of the grid can avoid any degree-\(b\) relation on \(N_b\) or more cells. One may also avoid any fixed finite lists of rational ratios of distinct widths or of distinct cofactors, using their nonconstancy in the affected free variable.

Consider comparing two cells with different row indices and different column indices. The resulting eight inputs are distinct. The four-versus-four cubic equality follows by comparing their discrepancies \(7\). All other frozen inequalities, and a nonzero total first-moment gap, can be imposed simultaneously. If a pair comparison uses precisely one companion endpoint of a cell, that output or raw power varies nontrivially with the companion choice. When it uses both, their signed difference of first or second powers is nonconstant along \(v^3-u^3=s_{ij}>0\). This follows directly by differentiating \(v=(u^3+s_{ij})^{1/3}\). The corresponding signed cubic difference is \(s_{ij}\). Substituting this expression into a cubic pair comparison either leaves a nonzero polynomial in the independently variable source endpoints or gives the nonzero constant \(7\) or \(-7\), if all four selected endpoints belong to the same cell. A first or second pair comparison with no companions involves only distinct source indices. The full first-moment difference also varies with a companion width from either cell. These finitely many conditions can be imposed with all minors: the polynomial conditions have bounded fibres in a suitable cell variable, and the nonconstant real power comparisons described here are strictly monotone in a suitable cell variable. Conditions only involving sources are imposed on their generic selection first.

Finally clear all denominators by one positive common multiplier \(L\). All equations and nonvanishing conditions are homogeneous in the appropriate degrees. The shared integer shift becomes \(7L^3=(2L)^3-L^3\) and also equals the difference of the two integer chords through the extra common endpoint. Further dilation scales every nonzero total first-moment gap linearly in the dilation. If required, add roots away from the used intervals until \(K\asymp M^{1/2}\). For fixed \(r\) this can meet both original cutoffs at \(\epsilon=1\), since their scale is \(M^{1/4}\). No uniform polynomial bound in \(r\) for the common denominator is supplied, and the construction has no assertion of near-sixth-power energy. It rules out a forbidden fixed-grid argument even with exact integer witnesses, full rank and the stated factor and spatial conditions.
