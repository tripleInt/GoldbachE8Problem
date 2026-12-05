# Pair deletion by short raw blocks and fixed eliminants

Let \(A\) consist of \(K\) distinct centered integer roots of absolute height at most \(M\) in the positive injective tail of a fixed centered cubic \(F(X)=X^3+\lambda X\). Write \(E=E_8(F,A)\) for its ordinary ordered moment and \(D=O_{F,\eta}(M^\eta)\), with arbitrarily adjustable height exponent. The statements concern any two designated slots of an eight-slot collision. They apply to the clean family by restriction. A signed raw variable may be reflected to write its key in sum form.

## Large common divisors of two fixed squarefree observations

Let \(U,V\in\mathbb Z[X]\) be fixed, nonzero and squarefree over \(\mathbb Q\). The number of ordinary rows whose two designated raw roots \(x,y\) satisfy
\[
U(x)V(y)\ne0,\qquad \gcd(U(x),V(y))\ge Q
\]
is at most
\[
 D E^{3/4}K(1+M/Q)^{1/4}.                                      \tag{1}
\]
A common divisor of two fixed bivariate integer polynomials may therefore be tested in this way if each unary eliminant is squarefree. It suffices to exhibit fixed squarefree \(U(x),V(y)\) each in the integer polynomial ideal of the two marked bivariate observations. Constant multiples of \(U,V\) are permitted with the same fixed losses. The exceptional rows on which a unary eliminant vanishes cost \(DK^5\): fix the exceptional root and five other slots and leave two same-side slots to the nonzero binary divisor bound.

For a proof, if \(W\) is fixed and squarefree, write \(B W+C W'=R\ne0\) with integer-coefficient polynomials and fixed nonzero integer \(R\). For \(p^e\Vert q\), at good primes \(p\nmid R\), the roots of \(W\) occupy at most \(\deg W\) classes modulo \(p^e\). For a bad prime put \(e_0=v_p(R)\). If \(e>e_0\), then \(v_p(W'(z))\le e_0\) at every root modulo \(p^e\). Two such roots congruent modulo \(p^{e_0+1}\) must agree modulo \(p^{e-e_0}\). Indeed if their distinct difference has valuation \(r>e_0\), the linear Taylor term has valuation \(r+v_p(W'(z))<2r\) and controls the full difference of values. For \(e\le e_0\) use the trivial modulus. CRT gives \(O_W((1+\deg W)^{\omega(q)})\) classes modulo one modulus \(m_q\gg_W q\). All moduli here are polynomially bounded in \(M\), since the fixed \(W(z)\) is nonzero for retained inputs. A nonzero constant \(W\) is immediate.

Put \(A_q(W)=\{z\in A:W(z)\ne0,\ q\mid W(z)\}\). Each class has its integer parameter in an interval of length \(O_W(1+M/q)\). The [parameter difference estimate](parameter-difference-bound-for-true-cubic-output-traces-20261204.md) applied on each class and the \(L^8\) triangle inequality give
\[
 \left\|\sum_{z\in A_q(W)}e(\alpha F(z))\right\|_8
 \le D(1+M/q)^{1/8}|A_q(W)|^{1/2}.
\]
Here the sum of square roots of the class sizes is bounded by the square root of the number of classes times the square root of the total size. For a fixed \(q\), use Hölder on the two designated slots and the unrestricted six slots to obtain \(D E^{3/4}(1+M/q)^{1/4}\sqrt{|A_q(U)||A_q(V)|}\). Each root with nonzero observation occurs in divisor-many \(q\). Sum over \(q\ge Q\) using Cauchy for the two multiplicities. This gives (1). The previously used [common raw gcd deletion](removing-large-native-gcds-before-stable-switching-20261204.md) is \(U=V=X\).

For an actual signed pair write \(h=x+y\) and \(B=x^2-xy+y^2+\lambda\). Because \(B=h^2-3hx+3x^2+\lambda\),
\[
 \gcd(h,B)\mid 3x^2+\lambda,\quad
 \gcd(h,B)\mid 3y^2+\lambda.                                  \tag{2}
\]
For \(\lambda\ne0\), both unary polynomials are squarefree. Likewise
\[
 \gcd(x,B)\mid y^2+\lambda,\qquad
 \gcd(y,B)\mid x^2+\lambda.                                   \tag{3}
\]
Thus (1) simultaneously removes any row in which some signed pair has \(\gcd(h,B)\ge Q\), \(\gcd(x,B)\ge Q\) or \(\gcd(y,B)\ge Q\), with one fixed multiple of the same bound. For \(\lambda=0\) the first condition forces \(\gcd(x,y)\ge\sqrt{Q/3}\) and the latter two each force \(\gcd(x,y)\ge\sqrt{Q}\). The same result in that case follows from raw gcd deletion with the square-root threshold. Signs do not change the absolute gcd. Fixed affine centering preserves the estimate for observations expressed in centered coordinates, after clearing fixed denominators.

In particular when \(M\asymp K^2\), for every fixed \(\sigma>0\) one can apply (1)–(3) with \(Q=K^\sigma\) and delete a power-saving count from a near-sixth family. This makes the raw width and cofactor almost coprime even for a nonhomogeneous centered cubic. In the [stable core](trimmed-pair-weights-and-stable-taxicab-switching-core-20261204.md) these restrictions then hold in every internal presentation. At a shared nonzero level \(n=h_iB_i\), take the valuations of absolute values and assign each prime to the factor with larger valuation in presentation \(i\). For \(t\) presentations set \(m_p=\max_i\min(v_p(h_i),v_p(B_i))\). The common reduced block \(p^{v_p(n)-m_p}\) divides its assigned factor in every presentation, and \(\prod_p p^{m_p}\le\prod_i\gcd(h_i,B_i)<Q^t\). This allows prime-block comparisons after deleting small factors, without assuming that the true auxiliary translated keys share the strengthened divisibility.

## Short blocks and marked pairs across a sparse graph of blocks

Partition \(A\) into subsets \(A_i\), each contained in a raw integer interval of length \(H\ge1\). More generally, the actual values on \(A_i\) may be bijectively parametrized by an integer set of difference cardinality at most \(O(H)\) with a fixed-degree interpolating polynomial as in the parameter difference estimate. Assume its constants and denominator exponent are uniform. Let \(G_{ij}\) be the zero-one adjacency matrix of any graph between the possible blocks of the two ordered marked slots. The number of collision rows for which the corresponding ordered block pair is an edge is at most
\[
             D E^{3/4} K H^{1/4}\,\|G\|_{\ell^2\to\ell^2}.     \tag{4}
\]
The two partitions may also differ. For the \(i,j\) term, apply Hölder to the two block Fourier factors and the remaining six unrestricted slots. The two localized \(L^8\) estimates cost \(D H^{1/4}\sqrt{|A_i||A_j|}\). Sum the terms by the operator norm against the two vectors with entries the square roots of the block sizes. Both vectors have Euclidean norm \(\sqrt K\). For example, maximum in- and outdegrees \(d_1,d_2\) give \(\|G\|\le\sqrt{d_1d_2}\).

For \,\(|x-y|\le H\), consecutive disjoint integer blocks of length \(H\) give a matrix with bounded degree. In a pair of fixed positive dyadic bands of comparable height the same works for any graph of boundedly many target windows per source block and conversely. Thus \(H=K^{2-\sigma}\) pays the rows with close designated raw roots at \(D K^{6-\sigma/4}\), using \(E\le DK^6\). This bound on an arbitrary marked pair is independent of the ratio of \(M\) to \(K^2\). With all 28 deletion masks, the near-sixth family can be pruned into a stable core whose eight roots in each row are separated by \(K^{2-\sigma}\). At critical height this is a stronger geometric separation than the short-divisor near-diagonal mask.

## Close endpoints of genuine switches and switching histories

Work with eight-distinct rows on the positive injective tail. A switch replaces the two designated coordinates, keeps their exact signed cubic key, and leaves the other six coordinates fixed. Exclude the identity and a transposition of two same-side roots. Each remaining switch changes both coordinates by injectivity. A fixed row admits at most \(D\) switches in any designated pair, since a nonzero cubic difference or a binary cubic sum has at most \(D\) representations. For a binary sum at level zero the raw width is positive and the positive-definite quadratic cofactor must vanish, giving only \(O_F(1)\) pairs.

Fix one marked old endpoint \(x\) and one marked new endpoint \(y\), each in one of the switched slots. If they are in the same slot, preserving the key fixes the nonzero cubic difference of the two remaining roots. If they are in different slots of the same sign, it again fixes a cubic difference, and equality of the marked roots would force a transposition. If their slots have opposite signs, it fixes a binary sum. Thus \((x,y)\) has at most \(D\) completions to the four switched roots. At the exact switch key there are at most \(DK^4\) choices for the six untouched roots, by fixing four and completing a same-side binary sum. Thus each prescribed pair of endpoint roots occurs in at most \(DK^4\) directed switches, with the adjustable height loss rebudgeted.

Apply the block notation of (4) to the marked old and new endpoints, and let \(\nu=\|G\|_{\ell^2\to\ell^2}\). Fix \(1\le T\le K\). Blocks with more than \(T\) roots have summed localized \(L^8\) norm at most \(DH^{1/8}K/\sqrt T\), by \(\sum_{|A_i|>T}\sqrt{|A_i|}\le K/\sqrt T\). The single-slot Hölder estimate, followed by the bound on switches per row, pays the switches meeting such a block at either endpoint. On the other blocks the two vectors of block sizes have squared norms at most \(KT\). There are at most \(\nu KT\) allowed raw endpoint pairs, each with the bound just proved. In total the number of switches is at most
\[
                 D\bigl(E^{7/8}H^{1/8}K/\sqrt T+\nu K^5T\bigr).       \tag{5}
\]
For bounded-degree adjacency, set \(T=K(H/K^2)^{1/12}\) when \(1\le H\le K^2\), and use \(E\le DK^6\). In particular the genuine switches with \(|x-y|\le K^{2-\sigma}\) cost \(DK^{6-\sigma/12}\) for \(0<\sigma<2\). When a raw additive energy bound \(E_{\rm raw}(A)\le DK^{2+\rho}\) is available, the number of close endpoint pairs is at most \(K+\sqrt{2H E_{\rm raw}(A)}\) by Cauchy on raw differences. In that case the direct completion count gives \(D(K^5+K^{6-(\sigma-\rho)/2})\).

The same estimate (5) holds for the endpoint roots of either of the following histories, with the ordered slot pattern fixed. Track a marked coordinate through the switches, with its slot just before and just after each step belonging to that step's pair. Consecutive steps use the same marked slot at their common row. The bound on the number of histories per initial or final row is \(D\) for a fixed number of steps, by iterating the divisor bound in either direction. It suffices to check the \(DK^4\) bound per fixed pair of endpoint roots.

- For \(1\le r\le5\), use \(r\) distinct edges of a tree forming a connected graph. Prescribe the \(r-1\) intermediate marked roots in at most \(K^{r-1}\) ways. Each switch is then recovered up to a divisor loss by the two-endpoint argument. The first switch incident to each of the \(r+1\) touched slots gives that slot's initial root. Fix \(5-r\) further initial roots and complete the two remaining slots by a binary sum or difference. An opposite-side zero residual is impossible in an eight-distinct row. The total cost is \(DK^4\).
- For a simple cycle of \(3\le r\le6\) slots, traverse its edges in cyclic order and transfer the marked slot across each edge. Denote the successive marked roots by \(x_0,\ldots,x_r\). Prescribe the \(r-2\) intermediate roots other than \(x_1\). The last switch recovers the root \(a\) present in the starting slot just before that switch, up to a divisor loss. That slot was untouched between the first and last switches, so \(a\) is also its root just after the first switch. From \(a\) and \(x_0\), the first switch fixes a nonzero cubic difference between \(x_1\) and the initial root at the next slot. This recovers \(x_1\) up to a divisor loss. Recover the other switched roots as before, and fix \(6-r\) untouched initial roots before a binary completion. The total cost is again \(DK^4\).

The untouched-slot completion in this argument requires at least two untouched slots. The cycle estimate uses the unchanged value in the starting slot between the first and last step. For any fixed collection of the displayed patterns and \(H=K^{2-\sigma}\), one can remove the initial rows of all such close histories as exceptions before stable-core peeling. At polynomial height, the removed rows are a power-saving count below sixth power. Excluding identities and same-side transpositions costs at most two choices per step in each stable fibre.

## Squarefree observations across a switch

One can also mark the two endpoint roots in (5) by \(\gcd(U(x),V(y))\ge Q\), with the fixed squarefree observations from (1), and with nonzero values. Put \(a_q=|A_q(U)|\), \(b_q=|A_q(V)|\), so \(\sum_{q\ge Q}(a_q+b_q)\le DK\). If either size is at most \(T\), summing \(a_q b_q\) over these \(q\) gives at most \(DKT\) endpoint pairs, counted with multiplicity. Otherwise \(\sum_q\sqrt{a_q}\le DK/\sqrt T\), and the localized single-slot norm at the old endpoint gives the first term in (5) with \(H=1+M/Q\). Thus the same bound holds with \(\nu=1\), including for the displayed fixed switching histories since the endpoint completion count is the same. Vanishing observations cost \(DK^5\) by the exceptional-row estimate and the bound on histories from a fixed row. This applies, for instance, to the horizontal chord between the old and new root at a switched slot, making its raw width and cubic cofactor almost coprime by (2).

## The square-root discriminant mask and recovery from only the cofactor modulus

In the signed convention define \(B(x,y)=x^2-xy+y^2+\lambda\) and \(L(x)=3x^2+4\lambda\). For any fixed \(R\ge1\), the original eight-rows with \(\gcd(B(x,y),L(x))\ge R\) in a marked pair cost
\[
                 D K^5+D E^{3/4}K(1+M/\sqrt R)^{1/4}.              \tag{6}
\]
For \(\lambda\ne0\), set \(d=\gcd(B(x,y),L(x))\) and \(m=\prod_{p^e\parallel d}p^{\lceil e/2\rceil}\). Then \(m\ge\sqrt d\), \(m\mid L(x)\), and \(m\mid 2y-x\), by \(4B=(2y-x)^2+L(x)\). Substitution gives \(m\mid4(3y^2+\lambda)\). Both unary polynomials are squarefree, so (1) proves (6), with their zero cases already covered. When \(\lambda=0\), prime by prime \(\gcd(B(x,y),3x^2)\le 3\gcd(x,y)^2\). If \(v_p(x)>v_p(y)\), then \(v_p(B)=2v_p(y)\), and the other case follows from \(v_p(3x^2)\). Apply raw gcd deletion. The analogous bound holds with \(L(y)\), and (5) gives the corresponding weaker power saving for a chord between fixed positions of two rows in a genuine short switching history.

After imposing \(\gcd(B(x,y),L(x))<R\), **one cofactor modulus suffices for the five-pin bound**. Pin \(x\) together with any four original slots away from \(y\). For each five-tuple provide a list of at most \(J\) positive integers \(q\ge Q_0\). The rows for which \(q\mid B(x,y)\) for a listed \(q\) have count at most
\[
                   D J\left(1+\frac{M\sqrt R}{Q_0}\right)K^5.    \tag{7}
\]
The two unspecified original slots besides \(y\) may be chosen on the same side, or completed by the nonzero difference bound on eight-distinct rows. For a fixed \(x,q\) the congruence \((2y-x)^2\equiv-L(x)\pmod q\) yields at most \(4^{\omega(q)}\) classes of \(y\) modulo a common modulus at least \(q/(2\sqrt{\gcd(q,L(x))})\). At \(p^e\parallel q\), if \(v_p(L(x))\ge e\), impose \(p^{\lceil e/2\rceil}\mid2y-x\). Otherwise a nonempty solution requires \(v_p(L(x))=2j<e\): divide \((2y-x)\) by \(p^j\) to solve a unit square-root congruence modulo \(p^{e-2j}\). There are at most two unit roots for odd primes and four at 2, giving residues of \(2y-x\) modulo \(p^{e-j}\). Passing to \(y\) can cost one factor 2 at the prime 2. CRT and \(\gcd(q,L(x))<R\) now bound the actual input choices by \(D(1+M\sqrt R/q)\). The remaining binary completion proves (7).

The list in (7) may in particular consist of divisors of any nonzero polynomial-height integer specified by the five pins, at cost \(J\le D\) per integer. For the two representations of one positive same-side key with raw sums \(h,h'\asymp X\), the common complementary divisor \(q=\gcd(B,B')\asymp X\gcd(h,h')\) works. At \(M\asymp K^2\) with all eight roots separated at scale \(K^{2-\sigma}\), this already gives \(q\gg M K^{-\sigma}\). The stronger shared raw gcd obtained by the divisor atom average gives \(q\ge X^{4/3-\rho}\) on a positive proportion of pairs for every fixed \(\rho>0\). Thus in this range a supplied common modulus directly recovers the missing endpoint at subpower or arbitrarily small fixed-power cost. No replacement endpoint, projective class, or width ratio has to be supplied. What still requires an argument is obtaining such a large divisor from only the five pinned original roots, with non-negligible coverage of the full collision family.

An exact finite check enumerated the congruence classes for \(\lambda=-12,-1,0,2,7\), \(-20\le x\le20\), and \(1\le q\le99\). In all 20,295 cases the computed modulus was at least \(q/(2\sqrt{\gcd(q,L(x))})\) and the genuine residues used at most \(4^{\omega(q)}\) classes. A separate exact check validated the norm identity in the [shifted-product note](vieta-intersections-of-two-ordinary-cubic-pair-chords-20261204.md) on 36,300 choices with three different cubic coefficient triples. These are checks of the displayed arithmetic formulas.

## Aggregating five-pin progression lists without paying their worst-case lengths

Fix a marked unpinned slot \(y\). At every ordered five-tuple of other original roots specify any list of at most \(J\) pairs \((m,r)\), where \(Q\le m\le M^{O(1)}\) and \(y\equiv r\bmod m\) is the marking condition. The signed binary residual after fixing \(y\) and the five pins must have divisor-many completions, as it always does on the eight-distinct branch. With \(H=1+M/Q\) and \(2\le T\le K\), the union of all marked rows has count at most
\[
           D\bigl(JK^5T+E^{7/8}H^{1/8}K^2T^{-3/2}\bigr).       \tag{8}
\]
For a class \(C=A\cap(r+m\mathbb Z)\) put \(n_C=|C|\). Classes with \(n_C<T\) yield the first term by pinning \(y\) as well. For the other classes, summed over all eligible \(m,r\), there is a height-uniform bound
\[
     \sum_{C:\,n_C\ge T} n_C^2\ll D K^2.
\]
Indeed \(n_C^2\ll n_C(n_C-1)\) for \(n_C\ge2\), and each distinct ordered root pair occurs in exactly one class per divisor of its nonzero difference. Here classes with the same subset of \(A\) and different moduli are still counted separately. A row whose marked root is in \(C\) costs at most \(D E^{7/8}H^{1/8}\sqrt{n_C}\) by the one-slot version of localized Hölder. On the heavy classes \(\sqrt{n_C}\le n_C^2T^{-3/2}\), which gives the second term. This proof requires no arithmetic restriction on which list is selected by any five-tuple.

When \(E\le DK^6\), \(H\le K^2\), and the balancing value \(T=K J^{-2/5}(H/K^2)^{1/20}\) lies in the indicated range, (8) is
\[
                  D K^6 J^{3/5}(H/K^2)^{1/20}.                 \tag{9}
\]
Choosing the nearest endpoint \(T=2\) or \(T=K\) if needed retains (8). At \(M\asymp K^2\) and \(Q=K^\sigma\), a divisor-sized list and one such congruence already constrain a power-saving subfamily. In higher height the modulus must reach \(M/K^{2-\delta}\) for a comparable gain. For the quadratic cofactor (7) with \(\gcd(B,L(x))<R\), this applies after replacing \(Q\) in (8) by a constant multiple of \(Q_0/\sqrt R\). When both discriminants are controlled, a stronger two-endpoint use of the heavy classes is possible.

The modular condition may be any bounded-degree unary polynomial in the free root. More precisely, let each of the five-pin tuples furnish \(J\) tests \(P(y)\equiv0\bmod q\), where \(P\in\mathbb Z[Y]\) is nonzero of degree at most \(d\), \(q\le M^{O(1)}\) and
\[
             q/\gcd(q,\operatorname{content}(P))\ge Q_1.
\]
The counts (8)–(9) then apply with \(Q=Q_1^{1/d}\) and the height loss enlarged. To see this, work at \(p^e\parallel q\), put \(s=\min_i v_p(P_i)\), and factor \(P(Y)=a\prod_j(Y-\alpha_j)\) in \(\overline{\mathbb Q}_p[Y]\). The Gauss norm of the coefficients is multiplicative, so in valuations
\[
       s=v_p(a)+\sum_{j:\,|\alpha_j|_p>1}v_p(\alpha_j).
\]
For an integer \(y\), all roots outside the unit ball contribute precisely these fixed valuations. If \(e>s\) then any congruence solution has \(|y-\alpha_j|_p\le p^{-(e-s)/d}\) for at least one root in the unit ball. Two integers assigned to the same such root agree modulo \(p^{\lceil(e-s)/d\rceil}\). Thus the congruence gives at most \(d\) classes modulo that power; when \(e\le s\) there is no restriction at \(p\). CRT gives at most \(d^{\omega(q)}\) classes modulo a common modulus at least \(Q_1^{1/d}\). Constant polynomials give no solutions if the effective modulus exceeds one. This extension handles arbitrary pin-dependent coefficients and singular \(p\)-adic roots, while requiring that the test be a nontrivial condition on just the marked free slot.
