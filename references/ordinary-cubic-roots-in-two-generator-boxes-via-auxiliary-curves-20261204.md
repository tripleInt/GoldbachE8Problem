# Ordinary cubic roots in a two-generator integer box

This is a paper argument for the rank-two primal container branch. Let \(F(x)=x^3+\lambda x\) with fixed \(\lambda\in\mathbb Z\), and let
\[
 G=t+d[0,L)+q[0,H),\qquad V=LH,\quad Y=\max(L,H).
\]
The intervals are integer intervals, and all generators and translations are integral. Reflections and translation allow positive generators. A zero generator is covered by the ordinary progression estimate. Let \(N\) count actual integer inputs \(1\le x\le M\) satisfying \(F(x)\in G\). In the polynomial-height regime \(V\le M^{O(1)}\), write \(D=C_{\lambda,\epsilon}(2+M)^\epsilon\), with adjustable exponent and the fixed height exponent understood. Then
\[
 \begin{split}
 N&\ll D\left[V^{1/3}Y^{1/6}+V^{2/9}Y^{1/3}\right], \tag{1}\\
 N&\ll D\min\left\{VY^{-2/3},\,
                         V^{13/27}\right\}. \tag{2}
 \end{split}
\]
In particular for \(M\le K^C\) with any fixed height exponent and \(V=K^{2+o(1)}\), all rank-two aspect ratios give \(N\ll K^{26/27+o(1)}\). If \(L,H=K^{1+o(1)}\), (1) gives \(N\ll K^{5/6+o(1)}\). The notation \(o(1)\) in these assertions allows an arbitrarily small additional fixed exponent in the estimates.

## The local modular determinant

Restrict to a positive dyadic tail \(x\asymp X\) with \(F'(x)\asymp X^2\), discarding a bounded initial segment and eventually paying a logarithm. For the actual hits let \(W\) be their raw diameter. Singletons cost one. After swapping the axes assume \(qH\ge dL\). The mean value theorem yields
\[
 W\ll X,\qquad WX^2\ll qH .
\]
Put \(P=V^{1/3}\). For a fixed arbitrarily small \(\sigma>0\), partition the raw hull into \(O(PM^\sigma)\) intervals of width at most \(R=W/(PM^\sigma)\). If \(R<1\) the total number of raw integers is already \(O(1+PM^\sigma)\). Otherwise
\[
 R^3L\ll qM^{-3\sigma}.
 \tag{3}
\]
Fix a raw interval, give each hit a choice of digits \(u,v\), and translate the raw integer coordinate by an integer to \(a=O(R)\). The polynomial \(B(a,u)=F(x)-t-du\) is monic cubic in \(a\), weighted degree three with weights \(1,3\) for \(a,u\), and is divisible by \(q\) at each hit. Use the columns \(a^i u^j\) for \(i+3j\le 3m\), with \(m\) a fixed integer to be chosen. Replacing them by
\[
 a^{i\bmod3}u^j B(a,u)^{\lfloor i/3\rfloor}
\]
is an integer triangular basis change with diagonal one, ordered by the \(a\) exponent. For every square evaluation determinant on as many hits as columns this gives divisibility by \(q^J\), \(J=\sum\lfloor i/3\rfloor\). The absolute determinant is at most \(C_m R^{\sum i}L^{\sum j}\). For this triangular monomial set,
\[
 \sum i=3J+O(m^2),\quad \sum j=J+O(m^2),\quad J\asymp m^3 .
\]
As \(R,L\le M^{O(1)}\), (3) makes the determinant strictly less than \(q^J\) by taking \(m\) large in terms of \(\sigma\) and the fixed height exponent, then \(M\) sufficiently large. Thus all these determinants vanish and the whole local set lies on a nonzero polynomial in \(x,u\) of bounded degree. The dimension argument also applies when fewer rows than columns occur. This determinant uses both the monic leading coefficient and the integer coordinates.

Factor the auxiliary polynomial over \(\mathbb Q\) and take the images of its curves under the finite map
\[
 (x,u)\longmapsto (u,v),\qquad v=(F(x)-t-du)/q .
\]
Finiteness follows from \(x\) satisfying the monic cubic over the digit ring. Each image closure is therefore an irreducible curve over \(\mathbb Q\), of bounded degree by elimination (equivalently Bézout against a pulled-back generic line). A geometrically reducible irreducible rational plane curve contains only boundedly many rational points, since a rational point is on distinct conjugate components. The same observation will apply below after pulling back. All degree bounds in this note are fixed independently of \(M,t,d,q\).

## Projected curves

Write \(C\) for one geometrically irreducible digit curve and \(e=\deg C\). An integral plane curve of fixed degree \(k\ge2\) that is absolutely irreducible has \(O_{k,\epsilon}(B^{1/k+\epsilon})\) integral points in a square of side \(B\), uniformly in its coefficients. Translation of the enclosing square by integer coordinates preserves this statement. We use [Bombieri and Pila, Theorem 5](https://people.maths.ox.ac.uk/pila/Ovals.pdf).

* If \(e\ge6\), apply this bound directly in the digital square of side \(Y\). This costs \(D Y^{1/6}\).
* If \(e=1\), the digit line contains either at most one integral point or an arithmetic segment of at most \(O(Y)\) lattice points. The image under \(t+du+qv\) is a constant or an ordinary progression of that many terms. In a raw interval of width \(R\) at height \(X\) the cubic capacity is \(D[1+(R/X)^{2/3}Y^{1/3}]\). Indeed for step \(h>0\) the raw hits occupy \(D\) residue classes of modulus at least \(h^{1/3}\) and have span \(\ll\min(R,hY/X^2)\). Maximizing this minimum divided by \(h^{1/3}\) gives the stated bound. If several points occur, \(h\) is at most a nonzero actual output difference. [Ordinary progression estimate](cubic-binary-sums-in-arithmetic-windows-20261204.md)
* Suppose \(2\le e\le5\), and put \(z=t+du+qv\) in the function field \(\mathbb Q(C)\). This is nonconstant, since \(C\) is not a line. If \(F(T)-z\) is irreducible over \(\mathbb Q(C)\), make an integral unimodular shear \(w=u+c v\) with \(c\) bounded in terms of \(e\). Avoid the at most \(e\) roots of the top homogeneous part \(C_e(-c,1)\), and also \(q-cd=0\). The equation for the pullback in \(x,w\) is obtained by replacing \(v\) in \(C(w-cv,v)\) with \((F(x)-t-dw)/(q-cd)\). It is irreducible over \(\mathbb Q\) because its coordinate algebra identifies with \(\mathbb Q[C][T]/(F(T)-z)\), a domain by monicity and the field irreducibility. Its degree in \(x\) and its total degree are both exactly \(3e\), since the \(v^e\) coefficient is a nonzero constant and every original degree-\(e\) monomial substitutes to degree at most \(3e\). Translate the raw interval to size \(O(R)\) and homogenize. The resulting irreducible ternary form still contains the monomial \(x^{3e}\). For an absolutely irreducible ternary form of degree \(k\), the number of primitive integer points in a box of side radii \(1,R',Y'\) is \(O_{k,\epsilon}((R'Y'/T^{1/k})^{1/k+\epsilon})\), where \(T\) is the largest box weight of a monomial with nonzero coefficient. The points with homogenizing coordinate one are primitive. Here \(k=3e\), \(R'\asymp R\), \(Y'\asymp_e Y\), and \(T\ge(R')^{3e}\). The bound is \(D Y^{1/(3e)}\), independently of the raw width. The conjugate-component observation covers the geometrically reducible case. [Browning and Heath-Brown, equation (2)](https://arxiv.org/pdf/math/0506497)
* Otherwise \(F(T)-z\) has a root \(r\in\mathbb Q(C)\). The pole degree of a nonconstant linear form \(z\) on the smooth projective normalization is at most \(e\), by intersection with a generic level line. Thus \(3\deg(r)=\deg(z)\le5\) and \(\deg(r)=1\). In particular \(\mathbb Q(C)=\mathbb Q(r)\). Both digits are rational functions of \(r\) of degree at most \(e\), again by intersection with generic coordinate lines. Smooth rational affine points have rational \(r\), since a pole of \(r\) would be a pole of \(z\). Singular digit pairs cost \(O_e(1)\). At each other hit \(F(x)=F(r)\), and \(x^2+xr+r^2+\lambda\ge3x^2/4+\lambda>0\) on the chosen tail. Hence \(x=r\). It remains to count pairs of rational digit functions of the actual integer root \(x\).

## Integral rational and polynomial digits

For each of the two degree-\(\le5\) digit functions in \(x\), the coefficients of a coprime integer numerator and denominator can be taken of height \(M^{O(1)}\) when there are more than ten actual inputs. Indeed eleven distinct inputs and their bounded integral digit values determine a rational function of degree at most five uniquely, and bounded-dimensional linear algebra on the evaluation equations supplies a bounded-height numerator and denominator, followed by cancellation. More explicitly the equations have twelve unknown coefficients at most; no nonzero solution has identically zero denominator when eleven distinct points occur. Coincidence follows by cross-multiplication with the true rational function, since a polynomial of degree at most ten vanishes at those eleven points. If a reduced denominator \(B\) is nonconstant, integrality implies \(B(x)\mid\operatorname{Res}(B,A)\ne0\) for the corresponding numerator \(A\). The divisor bound and bounded degree then leave at most \(D\) hits. Otherwise both digit functions are rational polynomials \(U,Z\) of degree at most five.

Here is a simultaneous coarse-to-fine residue statement for these polynomials. The finite set of integral hits is covered by \(D\) full integer progressions on each of which both \(U,Z\) take integer values at all integer parameters. At any prime dividing a coefficient denominator, and for each nonconstant polynomial separately, assign each actual input \(x\) to a closest root \(\alpha\) in \(\overline{\mathbb Q}_p\). In each nonempty class choose \(x_*\) maximizing \(\rho=|x_*-\alpha|_p\). All assigned inputs lie in the closed ball \(B(x_*,\rho)\). At any point of this ball, the distance to every root is at most its distance from \(x_*\), by ultrametricity and nearestness of \(\alpha\). The polynomial therefore stays \(p\)-integral on integer points of the ball. These points form one class modulo a power of \(p\), allowing exponent zero. If \(\rho=0\), this class of actual inputs is a singleton; choose a sufficiently small positive-radius ball about that root on which the polynomial is \(p\)-integral by continuity. Constant polynomials integral at an actual point impose no restriction. Intersect the at most five local balls for one polynomial with the at most five for the other. By CRT the number of full integer progressions needed is at most \(25^{\omega(Q)}\ll D\), where \(Q\) is the polynomial-height product of coefficient denominators. Other primes already have integral coefficients. This proves the statement.

On one of the progressions write \(x=x_*+b j\), \(b\ge1\), choosing \(x_*\) anew as an actual hit whenever shifting \(j\) is convenient. Both digit polynomials are now integer-valued in \(j\), so multiplying their coefficients by \(5!\) gives integers (Newton's finite differences). Intersect the raw window with the inverse images of the two closed digit intervals on the real \(j\)-axis. This is a union of \(O(1)\) real intervals and points, because the degrees are bounded. Consider a component with \(m_0\ge2\) distinct integer hits. It has length \(\gg m_0\), and \(b\ll R/m_0\). On this component both polynomials stay within their respective digital intervals. Markov's polynomial derivative inequality on this interval, after subtracting constants, bounds their order-\(i\) Taylor coefficients at an actual integer hit by \(O(L/m_0^i)\) and \(O(H/m_0^i)\) respectively for \(i\ge1\). Let \(\mathbf C_i\) be the two Taylor coefficients multiplied by \(5!\); these are still integral after recentering at that hit.

A nonproper box reduces to the elementary one-dimensional case. With \(g=\gcd(d,q)\), nonproperness gives \(q/g<L\) and \(d/g<H\), hence all outputs lie on an ordinary progression of length \(O(V)\). Its cubic capacity \(D V^{1/3}\) suffices. Hence assume properness. The polynomial identity
\[
 t+dU(x)+qZ(x)=F(x)
\]
holds everywhere by the function-field construction. Any nonzero leading coefficient vector \(\mathbf C_i\) with \(i>3\) therefore lies in the kernel of \((d,q)\). For sufficiently large \(m_0\), its two coordinates have absolute values strictly below \(L,H\) respectively, contradicting properness. We may assume degree at most three, absorbing bounded \(m_0\) directly.

Let \(x_0\asymp X\) denote the recentering hit. The cubic and quadratic coefficient identities are
\[
 (d,q)\cdot\mathbf C_3=5!b^3,\qquad
 (d,q)\cdot\mathbf C_2=3(5!)x_0b^2.
\]
Using just the first digit bounds in the two-by-two determinant gives
\[
 |\det(\mathbf C_3,\mathbf C_2)|
 \ll \frac{b^2 X L/m_0^3+b^3 L/m_0^2}{q}
 \ll \frac{P+1}{m_0^5}. \tag{4}
\]
For the second inequality use \(b\ll W/(P m_0)\), \(q\gg WX^2/H\), \(W\ll X\), and \(V=P^3\). Thus \(m_0\ll 1+P^{1/5}\) or the determinant vanishes. In the latter case \(\mathbf C_2=(3x_0/b)\mathbf C_3\), and \(\mathbf C_3\) is a nonzero integer vector. At least one coordinate then gives
\[
 Pm_0\ll X/b\ll Y/m_0^2,\qquad
 m_0\ll (Y/P)^{1/3}. \tag{5}
\]
Combining (4) and (5) and summing the bounded components and divisor-many residue progressions proves the polynomial-graph bound.

## Exponents

The preceding per-interval bound is
\[
 D\left[1+Y^{1/6}+P^{1/5}+(Y/P)^{1/3}
                         +Y^{1/3}P^{-2/3}\right].
\]
There are \(O(PM^\sigma)\) intervals. All logarithms, \(M^\sigma\), and the curve and divisor losses can be absorbed in \(D\) by initially budgeting smaller exponents. Since \(Y\ge V^{1/2}=P^{3/2}\), the term \(P^{1/5}\) is dominated by \(Y^{1/6}\). This yields (1).

Independently, slicing along the longer digit and applying the ordinary progression estimate gives \(N\ll D VY^{-2/3}\). Split at \(Y=V^{7/9}\). Below this point \(V^{2/9}Y^{1/3}\le V^{13/27}\) and \(V^{1/3}Y^{1/6}\le V^{25/54}\le V^{13/27}\). Above it the slicing bound is \(\le D V^{13/27}\). This proves (2).

For a general fixed integer cubic \(P_0(x)=a x^3+b_0 x^2+c_0 x+d_0\), pass to \(s=3a x+b_0\). The difference of \(27a^2P_0(x)\) and \(s^3+(9ac_0-3b_0^2)s\) is constant. The transformed two-generator set has the same digit lengths, and the two signs of \(s\) may be separated and reflected using oddness. Thus both estimates apply with constants depending on \(P_0\).

If a higher-rank progression has volume \(K^{2+o(1)}\), slicing all but two digits of combined volume \(V_2\) costs \(O(K^{2+o(1)}/V_2)\) two-generator pieces. Equation (2) then gives a fixed saving below \(K\) if \(V_2\ge K^{27/14+\delta}\). When the lengths of those two digits are \(V_2^{1/2+o(1)}\), equation (1) only requires \(V_2\ge K^{12/7+\delta}\).

The theorem applies directly to an actual two-generator integer GAP cover, including a bounded number of translates or a small fixed power loss in the volume when the resulting exponents still save. To turn it into an unconditional bound for all high-energy cubic supports would require a separate proof that such covers capture enough mass. The determinant and the root-ball step concern ordinary integer roots. The algebraic-integer Fourier comparison models do not satisfy these integrality requirements. No formal Lean verification is asserted.
