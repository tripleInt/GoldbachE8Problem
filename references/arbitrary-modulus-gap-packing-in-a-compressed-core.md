# Short normalized root pairs for any chosen moduli

Let \(P(X)=aX^3+bX^2+cX+d\) be fixed with \(a\ne0\). Work on the sufficiently large positive monotone convex tail, reversing the overall sign if necessary. The same fixed affine centering used in the [normalized cubic chord expansion](../research-root/global-cubic-chord-expansion.md) transfers all estimates below to \(P\), with fixed coordinate-scale factors. Write \(A\) for an actual support, \(Z=P(A)\), \(S=|3Z-2Z|\), and \(D=C_{P,\eta}(2+M)^\eta\) with rebudgetable exponent. For the compressed spectral core \(M\le K^B\) and \(S\le DK^{2+201\tau}\), where \(K\) is the original size parameter.

## A uniform bound for the number of input residue classes in one output ball

Take any positive modulus \(q\). For \(r\bmod q\) put
\[
 t_r=\gcd(P'(r),q(3ar+b),a q^2)>0.
\]
The gcd is unchanged on replacing \(r\) by \(r+qk\), by the triangular Taylor coefficient transformation in both directions. At most \(D\) positive values of \(t_r\) occur when \(q\le O_P(M)\), since they divide \(|a|q^2\). If any two distinct roots are congruent modulo \(q\) then \(q\le2M\). For all \(x\equiv r\bmod q\) the value \(P(x)\bmod qt_r\) is fixed by the same Taylor expansion.

For any fixed \(t>0\) and \(w\bmod qt\), there are at most \(3^{\omega(q)}\) classes \(r\bmod q\) such that \(t_r=t\) and \(P(r)\equiv w\bmod qt\), including at singular residues and for arbitrary prime powers in \(q\). Fix one integer representative of \(w\). At \(p^e\Vert q\) put \(s=v_p(t)\). The polynomial
\[
                    G(X)=p^{-e-s}(P(r+p^eX)-w)
\]
has integral \(p\)-adic coefficients, and at least one nonconstant coefficient is a unit by the definition of \(s\). It has a root in the closed unit ball of the algebraic closure of \(\mathbf Q_p\). Otherwise all roots would have absolute value greater than one, in which case \(G(X)=G(0)\prod_i(1-X/\alpha_i)\) would have every nonconstant coefficient of smaller absolute value than its integral constant coefficient. Thus \(P(X)-w\) has a root in \(r+p^e\mathcal O_{\overline{\mathbf Q}_p}\). These closed balls for distinct \(r\bmod p^e\) are disjoint, so at most three of them occur. CRT gives the stated bound. The proof also works for any degree with the gcd replaced by the full nonconstant Taylor content and three replaced by the degree.

## Joint real and residue packing

Fix a window \([R,R+W]\) with \(R\gg_P1,\ 1\le W\le3R\), a real grid of mesh \(q h\) with \(h\ge1\), and a Taylor stratum \(t\). A cell records both a mesh interval and a residue \(r\bmod q\) of that stratum. Keep those cells containing at least two points of \(A\) in the window. Let \(J\) be the number of kept cells, \(N\) the number of their points, and \(m\) the number of unordered pairs lying in the same kept cell. Then
\[
                            m\ge N/2,\qquad mJ\ge N^2/4 .
\]
Form the set of normalized chord vectors
\[
       \mathcal B=\left\{\left((y-x)/q,(P(y)-P(x))/q\right):\
                             x<y\hbox{ in one kept cell}\right\}.
\]
The vectors are distinct, because the width and value determine the smaller endpoint on a strictly convex tail. Let \(Y\) be their second-coordinate set and \(U=q(Y-Y)\). Then \(U\subseteq(2Z-2Z)\cap qt\mathbf Z\), and \(U\) has diameter \(O_P(R^2qh)\). Also
\[
             |\mathcal B-\mathcal B|\ll_P (1+h W/R)|U|.
\]
Indeed \((P(y)-P(x))/(qP'(R))\) differs from the normalized width by \(O_P(hW/R)\), so their integer differences permit just the displayed number of horizontal values per vertical difference.

One can choose \(\gg D^{-1}J\) actual anchors \(z_i=P(x_i)\) such that all the sets \(z_i+U\) are pairwise disjoint. Choose one point per kept cell. Separate these anchors by their output residue \(w\bmod qt\); translations belonging to different \(w\)'s are disjoint automatically. For fixed \(w\), each real mesh interval houses at most \(3^{\omega(q)}\) anchors by the preceding lemma. Keep one per mesh interval and then a constant fraction on sufficiently separated mesh intervals. Their physical input distances are large multiples of \(qh\); the lower derivative bound \(\gg_P R^2\) makes the corresponding outputs farther apart than \(\operatorname{diam}(U)\). This proves the disjoint packing and \(J|U|\ll D S\).

If \(N\ge K^{1/2}/D\), the normalized chord expansion at \(m\gg K^{1/2}/D\) gives \( |\mathcal B-\mathcal B|\gg D^{-1}m^{1+\beta}\) with a fixed \(\beta=\beta(B,P)>0\); one may choose the initial height exponent so that \(m\gg M^{1/(3B)}\). Combining the bounds shows
\[
                        N^{2+\beta}\ll D(1+hW/R) S .
\]
To aggregate across Taylor strata select the stratum with the largest number of points; its size is at least the total divided by \(D\). Thus the same bound with a rebudgeted \(D\) holds for all active cells at once, unless their aggregate is already \(O(DK^{1/2})\). The previously needed number of different active raw residues per real interval has disappeared from the right-hand side.

## Any modulus can be chosen after seeing the support

Let \(N_q(H)\) be the number of distinct roots lying on at least one pair \(x\ne y\) with \(q\mid x-y\) and \(|x-y|\le qH\), for \(H\ge1\). All such pairs with smaller endpoint below \(2qH\) lie in \([1,3qH]\). Treat this interval directly, with one physical cell and each actual residue as above. The horizontal normalized widths are at most \(3H\), so \( |\mathcal B-\mathcal B|\ll(1+H)|U|\) without a derivative lower bound. Choose one anchor per distinct output residue to pack \(\gg J/D\) disjoint translates. Endpoints below the fixed monotone tail may be removed at the start as usual. The other pairs lie in \(O(\log M)\) windows \([R,4R]\); three grids of mesh \(3qH\) suffice to cover every pair in a common cell. Therefore, uniformly in \(q\),
\[
 N_q(H)\ll D\big(K^{1/2}+((1+H)S)^{1/(2+\beta)}\big).
\]
In the compressed near-sixth-power core this gives \(N_q(K^\gamma)\le DK^{1-\zeta}\) for any fixed \(\gamma,\zeta>0\) satisfying \(201\tau+\gamma+(2+\beta)\zeta<\beta\). A menu of at most \(K^u\) arbitrary moduli, adaptive to the whole support, has at most \(DK^{1-\zeta+u}\) incident roots. Its pinned-energy cost is at most \(DK^{6-\zeta+u}\), negligible against the extracted \(D^{-224}K^{6-225\tau}\) when \(\zeta-u>225\tau\) with room for the height losses. Both the singular part and the small-endpoint part are uniform for large \(q\).

## What would force coverage

For general polynomial-height integral supports, there need be no shared small-ratio modulus covering even two different unordered input pairs. Given \(H=\lceil K^\gamma\rceil\), choose an integer \(C>10HK^3\) and set \(a_i=i+C i^2+C^2i^3,\ 1\le i\le K\). If two positive widths have ratio \(u/v\) with \(1\le u,v\le H\), the corresponding equality between \(u(a_j-a_i)\) and \(v(a_l-a_k)\) separates its three base-\(C\) coefficients by their size. Equality of the first two weighted differences gives \(i+j=k+l\); the third gives \(i^2+ij+j^2=k^2+kl+l^2\). Their sums and products agree, yielding identical ordered endpoints. Consequently one \(q\) can cover at most one pair at normalized length at most \(H\). Taking \(C\asymp HK^3\) keeps height polynomial and the univariate second-difference bound for \(P(a_i)\) gives \(E_8\ll D K^5\) on this example. This rules out a universal coverage lower bound from size and polynomial height alone. A lower bound from the *spectral compression itself* would constitute the missing implication.
