# Repeated six-difference shapes cost less than fifth power on the compressed core

Work with \(F(z)=z^3+\lambda z\) on its positive increasing strictly convex tail and with an actual \(A\) of size at most \(K\). Write \(Z=F(A)\), \(V_2=|2Z-2Z|\), \(V=|3Z-2Z|\), and \(D=C_{F,\eta}(2+M)^\eta\) with reassignment of the height exponent. Use the [two-step witness records](two-step-witness-moment-profiles-over-all-four-sum-levels.md), weighted by \(1/r_4(T)\) for each actual ordered opposite quartet of level \(T\).

In one record let the first substitution compare \((a,b,s)\) with \(s-d_1,s-d_2,s-d_3\), and the second compare \((a,b,t)\) with \(t-e_1,t-e_2,t-e_3\). The six differences are nonzero by clean disjointness at the two turns. Define
\[
 Q_{\boldsymbol d}(s)=\sum_{i=1}^3 F(s-d_i)-F(s),\qquad
 N=\prod_{i=1}^3 d_i e_i .
\]
They satisfy \(Q_{\boldsymbol d}(s)=Q_{\boldsymbol e}(t)=C=F(a)+F(b)>0\), while \(T=C+F(s)+F(t)\). Each \(Q_{\boldsymbol d}\) is a cubic with leading coefficient two. For a fixed shape \((\boldsymbol d,\boldsymbol e)\) and fixed \(C\) there are at most nine ordered pairs \(s,t\). Each \(C\) has \(D\) positive ordered binary anchor representatives, and all compatible opposite quartets on its resulting level have total normalized weight at most one. A fixed nonzero \(N\) has only \(D\) ordered signed factor shapes, since \(|N|=O(M^6)\).

Call a shape repeated if it admits two different positive \(C,C'\) with actual anchor pairs and actual branch roots in \(A\). The second realization need not itself have positive weight in the final filtered core. The entire normalized weight on repeated shapes satisfies
\[
 \boxed{\qquad \Phi_{\mathrm{rep}}\ll D\, V_2^2 V^{1/3} .\qquad} \tag{1}
\]
In particular if \(V_2,V\le D K^{2+O(\tau)}\) this is \(D K^{14/3+O(\tau)}\). The estimate concerns the whole repeated-shape branch, even if several shapes factor the same numerical \(N\).

## Raw widths in a compressed set

For \(u\ne0\) let \(A_u=\{p\in A:p+u\in A\}\) and \(n_u=|A_u|=n_{-u}\). Then
\[
 \sum_{u\ne0} n_u^2\ll D V_2,\qquad
 \max_{u\ne0} n_u\ll D V^{1/3}. \tag{2}
\]
For the first claim take \(u>0\) and \(Y_u=\{F(p+u)-F(p):p\in A_u\}\). The positive values are distinct by strict convexity. The number of ordered pairs with a prescribed sum in \(Y_u+Y_u\) is \(D\) uniformly in \(u\). Indeed
\[
 4(F(p+u)-F(p))=u[3(2p+u)^2+u^2+4\lambda] .
\]
The sum fixes the sum of two integral squares. The ordered signed representation bound for that norm is divisor-sized, with the zero case also bounded. All elements of \(Y_u+Y_u\) are strictly positive, belong to \(2Z-2Z\), and are divisible by \(u\). Thus summing \(|Y_u+Y_u|\gg n_u^2/D\) over \(u>0\) charges each positive output only divisor-many times.

For the maximum in (2), apply the [arbitrary-modulus Taylor packing](arbitrary-modulus-gap-packing-in-a-compressed-core.md) at \(q=u\). Choose one Taylor-content stratum \(t\) and one multiplicative increment band \([B,5B/4)\) retaining \(\gg n_u/D\) roots of \(A_u\). Write \(Y'\) for their increments. Let \(y_0=\min Y'\) and \(U=Y'+Y'-2y_0\). Its \(\gg n_u^2/D\) elements belong to \(ut\mathbf Z\) and lie in \([0,B)\). All chosen input roots \(p\) satisfy \(F(p)\bmod ut=F(p\bmod u)\bmod ut\). In each such output class, at most \(3^{\omega(u)}\) input residues mod \(u\) occur, by the Taylor root-ball lemma. Keep the largest input residue for each output class. This leaves \(\gg n_u/D\) anchors. Two retained anchors in the same output class have the same input residue, so their disjoint half-open intervals \([p,p+u)\) yield disjoint output intervals \([F(p),F(p+u))\). Distinct output classes give disjoint translates \(F(p)+U\) by congruence. All the translates lie in the common translate \(-2y_0+(3Z-2Z)\). Their total cardinality proves the second estimate in (2). No bound on the physical size of \(u\) and no prior root separation are required.

## Counting two different shared centers using both cubic coordinates

Suppose a fixed shape has centers \(C\ne C'\), realized at positions \(s,t\) and \(s',t'\). Then \(u=s'-s\ne0\) and \(v=t'-t\ne0\). The four roots
\[
 (p_1,p_2,p_3,p_4)=(s-d_1,s-d_2,s-d_3,s)
\]
all belong to \(A_u\), and their corresponding order in the second branch \((z_1,z_2,z_3,z_4)=(t-e_1,t-e_2,t-e_3,t)\) belongs to \(A_v\). With \(\boldsymbol\sigma=(1,1,1,-1)\) and
\[
       B_u(p)=\bigl(F(p),F(p+u)-F(p)\bigr)
\]
the two original and translated identities give
\[
           \sum_j\sigma_j B_u(p_j)=(C,C'-C)
                           =\sum_j\sigma_j B_v(z_j). \tag{3}
\]
For fixed \(u,v\), the two ordered lists determine the shape, both pairs of positions and both shared center values. Thus there is no search over another set of centers after (3).

For each \(u\), the ordinary eighth energy of \(B_u(A_u)\) is bounded by \(D n_u^5\), uniformly even when \(u\) varies with the support. A two-coordinate collision already satisfies the original cubic equality. Equality of the second coordinate imposes on its total raw power discrepancies the extra line
\[
                              \Delta_2+u\Delta_1=0 .
\]
The uniform [algebraic moment-curve bound](../research-root/algebraic-moment-curve-fibre.md#A-global-bound-for-an-algebraic-relation-between-both-sides) counts at most \(D n_u^5\) such distinct-input rows. To use its signs, partition the eight slots into quartets each containing two positive and two negative slots. Use the actual slot signs of each quartet for its square-gap separator. Its linear relation in the two groups' first moments and square gaps has nonzero square-gap coefficients. Repetitions cost \(O(D n_u^5)\) even using only the first coordinate. Across opposite sides cancel a shared root and complete the remaining six-slot equality by a positive binary sum after four free slots. For a same-side repeat choose its root and four other inputs and leave two output slots of the opposite side for the positive binary recovery. All bounds remain valid for small \(n_u\).

The squared \(\ell^2\) norm of the representation counts for \(\sum_j \sigma_j B_u(p_j)\) equals this ordinary eighth energy by exchanging the negative entries between the two copies. Cauchy–Schwarz over the complete two-coordinate target in (3) gives at most \(D(n_u n_v)^{5/2}\) records for this \(u,v\). Hence the total number of pairs of distinct-center realizations, before listing the binary anchors or opposite quartets, is bounded by
\[
 D\left(\sum_{u\ne0}n_u^{5/2}\right)^2
       \le D\,(\max n_u)\left(\sum_{u\ne0} n_u^2\right)^2
       \ll D V^{1/3}V_2^2 .
\]
Every realization on a repeated shape has at least one such different-center partner. It contributes at most \(D\) normalized weight after the actual anchor pairs and opposite quartets are restored. This proves (1). A retained shape with just one center can still admit several choices of \(s,t\); the bound of nine above accounts for them.

## Implications and limits

On the same compressed support with near-sixth-power energy, take the genuine filtered family with \(|\Gamma|\gg D^{-1}E\). Its total normalized mass satisfies \(\Phi_\Gamma\gg|\Gamma|^3/(K^6E)\gg D^{-1}K^{6-O(\tau)}\). For small \(\tau,\eta\) the weight (1) is negligible. Each remaining \(N\) has at most \(D\) normalized weight: there are divisor-many shapes, one relevant center per shape, at most nine position pairs, and divisor-many positive anchor pairs. The entire surviving measure therefore forces \(\gg D^{-1}K^{6-O(\tau)}\) distinct actual integer product labels \(N\). Two different shapes with the same \(N\) may have different centers; no uniqueness of \(C\) from \(N\) alone is asserted. The formula for the independent single-product label is also in [the global product calculation](../research-root/global-product-tag-for-two-step-witnesses.md).

This yields an ordinary-row corollary with an explicit coverage hypothesis. If an initial row has at least an \(\alpha\) fraction of its clean two-step records on repeated shapes, it supplies normalized bad weight \(\gg\alpha H^2/(D K^2)\), since \(r_4(T)\le D K^2\). Hence the total number of such initial rows is at most \(D\alpha^{-1}K^2 H^{-2} V_2^2 V^{1/3}\). At the near-sixth-power scale \(H=K^{1-O(\tau)}\), a fixed positive \(\alpha\) gives \(D K^{14/3+O(\tau)}\) initial rows, below fifth power for sufficiently small losses.

The preceding upper bounds pay for repeated shapes. They do not prove that many unrestricted witnesses must repeat a shape or a product, and no upper bound below \(K^{6-O(\tau)}\) on the number of unrestricted products \(N\) has been established. In particular neither an ordinary fixed saving nor the general fifth-power endpoint follows from (1).
