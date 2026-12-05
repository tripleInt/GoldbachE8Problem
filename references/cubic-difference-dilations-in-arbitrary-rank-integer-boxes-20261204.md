# Dilations of ordinary cubic differences and integer boxes in every fixed rank

The fixed-rank bound is formula (5), proved in “Strong form using the ordinary root classes of each digit class”. In rank $r$ the occupancy exponent is $r/(2r+1)$. The dual lattice argument proves the same fixed-rank exclusion on the frequency side. At least half the logarithmic box volume must come from short directions in any near-optimal example of growing rank. The final section proves the unconditional normalized moment bounds (7) and (8), including an iterated-logarithmic saving.

Let \(F\in\mathbb Z[X]\) have degree three and let \(M\ge2\). Write \(D=(2+M)^{o(1)}\), equivalently a factor \(C_{F,\eta}(2+M)^\eta\) for arbitrary \(\eta>0\). All points counted below have ordinary integer roots \(1\le x\le M\). The arithmetic statement is a through-zero statement, with a multiplier varying in an ordinary interval of positive integers.

## Uniform power saving on the multiples of any step

For every \(0\ne h\in\mathbb Z\) and \(H\ge1\),
\[
 \#\{1\le m\le H:hm=F(a)-F(b),\ 1\le a,b\le M\}
 \ll_F D H^{2/3}.                                                   \tag{1}
\]
Additionally, a fixed nonzero output difference has at most \(D\) ordered representations. Both bounds are independent of the set of allowed roots.

For completeness write \(F(x)=Ax^3+Bx^2+Cx+E\), set \(s=3Ax+B\) and \(\lambda=9AC-3B^2\). Multiplication of all output differences by \(27A^2\) gives differences of \(\Phi(s)=s^3+\lambda s\); \(|s|\ll_F M\). Thus it is enough to consider arbitrary signed integer arguments of \(\Phi\) of that height. By swapping arguments take \(h>0\). For a nonzero raw difference \(g=a-b\), the other factor \(T=a^2+ab+b^2+\lambda\) is positive except when both roots are bounded in terms of \(\lambda\). Those bounded pairs contribute \(O_\lambda(1)\). Hence \(g>0\) and
\[
 hm=gT,\qquad 4T=g^2+3(a+b)^2+4\lambda.
\]
Put \(d=(g,h)\), \(k=g/d\), \(j=h/d\). Then \(j\mid T\), so \(T=j\ell\) and \(m=k\ell\) with \(k,\ell\) positive integers. If any hit occurs then \(h\ll_F M^3\). There are at most \(D\) choices of \(d\).

If \(k\le H^{1/3}\), fix \(d,k\). There are \(O(D(1+\sqrt{H/k}))\) possible \(\ell\le H/k\), by counting the squares in the progression
\[
 (3(a+b))^2=12j\ell-3d^2k^2-12\lambda .
\]
Here is the elementary uniform estimate used for this count. In an integer progression of positive step \(s\ll_F M^{O(1)}\), with \(L\ge1\) consecutive terms, all nonnegative square roots lie in an interval of length at most \(\sqrt{sL}\). The congruence \(z^2\equiv c\bmod p^e\) places \(z\) in at most two classes modulo \(p^{\lceil e/2\rceil}\). Indeed if three roots belong to three different such classes, the integral second divided-difference identity for \(X^2-c\) at these three integers gives \(1\) as a sum of rationals of strictly positive \(p\)-adic valuation: each numerator is divisible by \(p^e\), and each denominator is a product of two differences, each of valuation at most \(\lceil e/2\rceil-1\). CRT now gives at most \(2^{\omega(s)}\) classes modulo a common modulus at least \(\sqrt s\). This proves \(O(D(1+\sqrt L))\), including \(p=2\). Summing in \(k\le H^{1/3}\) gives \(O(D H^{2/3})\).

If \(k>H^{1/3}\), then \(\ell\le H^{2/3}\). For fixed \(d,\ell\), the representations satisfy
\[
 (dk)^2+3(a+b)^2=4j\ell-4\lambda .
\]
The right side, whenever represented, is \(O_F(M^2)\) by the left side, and is positive because \(dk\ne0\). The Eisenstein norm bound gives \(O(D)\) choices of the pair \((dk,a+b)\): \(u+v\sqrt{-3}\) is an Eisenstein integer of norm \(u^2+3v^2\), and the Eisenstein integers have unique factorization and six units. Summing in \(\ell,d\) proves (1). Finally, for fixed nonzero output difference \(n\), the nonzero integer \(g\mid n\) leaves a quadratic for \(b\) with at most two solutions. This gives the asserted multiplicity.

## Collision counting after division of digit differences

Let \(G=t+\sum_{i=1}^{r}d_i[0,L_i)\) be any ordinary integer box with \(L_i\ge1\) integral. Properness and bounds on the individual generators are unnecessary. Let \(S\subseteq G\) be a set of \(n\) distinct actual cubic output values, of volume \(V=\prod_i L_i\) for the containing box. Choose one integral digit vector per \(s\in S\). For any integer \(Q\ge1\) put
\[
 T_{2Q}=\prod_i\min(2Q,L_i),\qquad
 U_Q=\prod_i (1+2\lfloor (L_i-1)/Q\rfloor).
\]
Whenever \(T_{2Q}\le n/2\) one has the explicit scale bound
\[
 n^2 \ll_F D\,T_{2Q} U_Q\,Q^{-1/3}.                               \tag{2}
\]
In particular \(T_{2Q}U_Q\le6^r V\), and a sharper bound replaces \(r\) here by the number of nontrivial sides of lengths strictly greater than \(Q\). For \(L_i\le Q\) the local product equals \(L_i\); for \(L_i>Q\) it is at most \(6L_i\).

Indeed, for each integer \(Q<q\le 2Q\), digitwise reduction modulo \(q\) uses at most \(T_{2Q}\) classes. The number of ordered pairs of distinct elements in the same class is at least \(n^2/T_{2Q}-n\ge n^2/(2T_{2Q})\). Each gives a normalized digit difference \(u=(v_s-v_{s'})/q\) in the same box of \(U_Q\) integral vectors for every \(q\). It has nonzero scalar projection \(h(u)=\sum_i d_i u_i\), since \(s,s'\) are different values. For fixed \(q,u\), the nonzero actual output difference \(qh(u)\) has at most \(D\) ordered root representations, hence at most \(D\) ordered digit pairs. Keeping only distinct \((q,u)\) therefore gives at least \(Q n^2/(2D T_{2Q})\) incidences. For fixed \(u\), equation (1) bounds the possible \(q\) by \(D(2Q)^{2/3}\). This proves (2).

For arbitrary \(r\ge1\), put \(m=n^{1/r}\). If \(m\ge 8\), the choice \(Q=\lfloor m/4\rfloor\) satisfies \(Q\ge m/8\) and \((2Q)^r\le n/2\). Hence
\[
 n^{2+1/(3r)}\ll_F D\,6^r V.                                       \tag{3}
\]
If \(m<8\), the same inequality with \(8^r\) in place of \(6^r\) follows from \(n\le V\) and \(m^{1/3}<2\), enlarging the absolute constant. In particular in every fixed rank,
\[
 |F([1,M])\cap G| \ll_{F,r,\eta} M^\eta V^{\,3r/(6r+1)}.           \tag{4}
\]
The exponent is \(9/19\) in rank three. In rank two this uniform arithmetic argument gives \(6/13<13/27\). The separate modular auxiliary-curve result retains its stronger balanced-rank-two bound. Counting roots instead of outputs adds at most the fixed degree three.

One can sharpen the elementary selection in (3) using the actual side lengths, or use (2) for any admissible \(Q\). For example if \(T_{2Q}\le n/2\), the estimate
\[
 n^2\ll_F D\,6^{\,\#\{i:L_i>Q\}} V Q^{-1/3}
\]
allows arbitrarily many short sides. If \(V\le n^{O(1)}\) and \(Q\ge n^\delta\) for fixed \(\delta>0\), the exponential constant is bounded because at most \((\log V)/\log Q\) sides exceed \(Q\). Thus a near-optimal box with \(V=n^{2+o(1)}\) and \(M=n^{O(1)}\) must satisfy \(\prod_i\min(2Q,L_i)> n/2\) at every fixed power scale \(Q=n^\delta\), even if the nominal rank grows.

## Scope

Applied after pinning a root in \(F(A)+F(A)\), (4) excludes economical bounded-rank boxes holding near-full genuine pair-sum support. Explicitly, \(\kappa_r=3r/(6r+1)\), and \(J\) such boxes of total volume \(V_0\) hold at most \(D K J^{1-\kappa_r}V_0^{\kappa_r}\) pair sums. At \(V_0=K^{2+o(1)}\), any exponent \(J\le K^\rho\) with \(\rho<1/(3r+1)\) is excluded for near-full coverage. Each box may have its own generators, translations and side lengths.

The scale conclusion is a necessary condition on an actual container of near-square-root cubic occupancy. The existence of a bounded-rank container capturing that occupancy from small doubling with a polynomially growing doubling parameter is a separate open step. A collection of very many small sides can violate the hypothesis \(T_{2Q}\le n/2\) at all polynomial scales. No fixed saving for unrestricted \(E_8\) or the final fifth-power estimate follows here.

## A boundary for growing-rank and affine-offset arguments

The thick Fourier model of [the large-spectrum obstruction](thick-large-spectrum-rank-one-cover-obstruction.md) meets even an *affine* progression occupation bound for all of its nonzero scalar differences. Keep its notation \(S\subset D_0\) up to translation, \(|D_0|\asymp K^2\), \(V\gg K^3\), \(|\Omega|\asymp P/K^2\). The construction ensures all \(d\in D_0\) have all \(d\xi/P\) within a small fixed distance of zero modulo one, for \(\xi\in\Omega\). Shrinking the construction's fixed constant if needed, every \(d\in D_0-D_0\) thus has \(|\widehat {1_\Omega}(d)|\gg|\Omega|\). Its Fejér progression estimate then applies without change to this entire difference set, giving for every affine integer progression \(I\) of \(H\) terms
\[
 |(S-S)\cap I|\le |(D_0-D_0)\cap I|
 \ll_r K^\varepsilon(1+HK^2/V)
 \ll_r K^\varepsilon(1+H^{2/3}).
\]
For the last inequality trim \(I\) to the support hull of length \(O(V)\), then use \(K^2\ll V^{2/3}\). The Fejér estimate uses no randomness of the subsequently thinned support. The multiplicity bound \(O(\log K)\) for nonzero realized differences and the near-sixth energy survive the thinning described in that note. Fixed exponents in the height and in \(P\) may be retained while the chosen rank depends on \(\varepsilon\). Taking \(\varepsilon_j\to0\) and, for each \(j\), a sufficiently large \(K_j\) to absorb all constants gives a sequence with a \(K_j^{o(1)}\) affine difference-progression bound and energy \(\gg_r K_j^6=K_j^{6-o(1)}\). It even permits positive algebraic integer cubic roots, by the last translation in that construction.

This does not contradict (3): its fixed-r saving depends on \(r\), and the comparison can use increasing rank as \(\varepsilon\to0\). It does show that the two scalar Fourier compressions, integer labels, divisor-scale nonzero difference multiplicity and the strengthened affine difference occupancy alone cannot force any uniform fixed power saving. Additional ordinary-root arithmetic must act on the same core.

## Rank-free collision count and the limitation of offsets

For an arbitrary set \(S\) of \(n\) distinct actual output values define
\[
 \mathcal H_Q(S)=\bigcup_{Q<q\le2Q} q^{-1}((S-S)\cap q\mathbb Z)\setminus\{0\}.
\]
If \(2Q\le n/2\), reducing the actual integers in \(S\) modulo \(q\) yields at least \(n^2/(4Q)\) ordered nondiagonal pairs per \(q\). A fixed \((q,h)\) has at most \(D\) such pairs, and fixed \(h\) supports at most \(D Q^{2/3}\) different \(q\) by (1). Consequently
\[
 |\mathcal H_Q(S)|\gg D^{-1}n^2 Q^{-2/3}.
\]
This is an unconditional expansion by \(Q^{1/3}\), relative to the base scale \(n^2/Q\), on the identical set of true roots. The same counting permits a prescribed partition for each \(q\) into classes on which all output differences are divisible by \(q\). If there are at most \(T\le n/2\) classes for each \(q\) and all normalized differences lie in one set \(\mathcal H\), then \(n^2\ll D\,T|\mathcal H|Q^{-1/3}\). This is the non-box formulation underlying (2).

For a translated progression \(t+h[1,H]\), (1) bounds the number of representable values by \(O(D(1+(|t|+H|h|)/\gcd(t,h))^{2/3})\), by applying it with step \(\gcd(t,h)\) and allowing both signs. This saves a fixed power below \(H\) when the displayed quotient is at most \(H^{3/2-\delta}\). No bound uniform in arbitrary larger offsets is asserted.

## Strong form using the ordinary root classes of each digit class

The best uniform fixed-rank exponent obtained here is
\[
 \boxed{\displaystyle |F([1,M])\cap G|
 \ll_{F,r,\eta} M^\eta V^{\,r/(2r+1)}.}                            \tag{5}
\]
The exponents are \(1/3,2/5,3/7\) in ranks one, two and three. This supersedes (4) and saves below \(V^{1/2}\) in every fixed rank. The arithmetic mechanism is recovery of a pair and a varying divisor from one normalized scalar.

First, for ordinary distinct root pairs \(a,b\) and arbitrary positive \(q\mid(a-b)\), define
\[
 h=(F(a)-F(b))/q.
\]
For all \(h\ne0\), the total number of triples \((a,b,q)\) producing this \(h\), simultaneously over all \(q\), is \(O(D)\). For the centered odd cubic this follows from \(h=((a-b)/q)(a^2+ab+b^2+\lambda)\): the second factor is a nonzero signed divisor of \(h\), and each possible value specifies \( (a-b)^2+3(a+b)^2=4(h/((a-b)/q)-\lambda)\). A positive right side gives at most \(D\) pairs by the Eisenstein norm. The zero level is impossible when \(a\ne b\). Each pair recovers \(q\) from its nonzero output difference. For a general \(F\), multiply the output by \(27A^2\) and make the preceding affine change in the root. Divisibility of \(a-b\) by \(q\) ensures divisibility of the new difference by \(q\); the scaled \(h\) is still polynomial in \(M\). All bounds are uniform in the chosen root subset.

This already gives a rank-free conclusion. Choose one ordinary root for every one of \(n\) distinct values. For every \(1\le Q\le n/4\), the set
\[
 \{(F(a)-F(b))/q: Q<q\le2Q,\;a\ne b,\;a\equiv b\bmod q\}
\]
has at least \(D^{-1}n^2\) distinct nonzero members. Indeed each \(q\) has at least \(n^2/q-n\ge n^2/(2q)\) eligible ordered pairs before applying the simultaneous recovery. No primal or dual container is used in this conclusion.

The information in a digit residue class allows that recovery to be used in a box at no power cost. Let \(Q\) be sufficiently large in terms of \(F\) and use primes \(Q<p\le2Q\) not dividing the leading coefficient of \(F\). There are \(\gg_F Q/\log(2Q)\) of them, by the prime number theorem. The digit classes modulo \(p\) force the actual integer output modulo \(p\), since its readout is an integral linear form with a fixed translation. A fixed output class has at most three raw classes above it, by the ordinary field bound on roots of a nonzero cubic. Refining each occupied digit class to record the raw residue therefore gives at most \(3T_{2Q}\) cells. Whenever \(3T_{2Q}\le n/2\), each prime thus gives at least \(n^2/(6T_{2Q})\) ordered distinct pairs agreeing in every digit and in their raw residue. Their normalized digit difference \(u\) lies in the same box of \(U_Q\) values for every prime. The normalized scalar \(h(u)\ne0\) recovers \((a,b,p)\) in \(D\) ways, by the preceding paragraph. Choosing one digit vector and one root per original value makes this also a bound on the actual collision count for each \(u\). Summing over primes and absorbing \(\log(2Q)\) in \(D\) gives
\[
 \boxed{\displaystyle
       n^2\ll_F D\, T_{2Q} U_Q/Q
       \le D\,6^{\,\#\{i:L_i>Q\}} V/Q,\qquad 6T_{2Q}\le n.}       \tag{6}
\]
Small bounded \(Q\) can be left out in this scale assertion. For fixed rank take \(Q=\lfloor n^{1/r}/20\rfloor\) once this exceeds the fixed prime cutoff. Then \(6(2Q)^r\le n\), and (5) follows. With explicit rank dependence, enlarge a constant \(C_F\) to cover the case \(n^{1/r}\) below its cutoff: in that case \(n\le V\) and \(n^{1/r}\le C_F\) imply \(n^{2+1/r}\le C_F^{r+1}V\). In all cases
\[
                       n^{2+1/r}\ll_F D\,C_F^{r+1}V .
\]
All earlier cover statements now hold with \(\kappa_r=r/(2r+1)\). For the primal pair-sum cover the threshold is \(J\le K^\rho\) with \(\rho<1/(r+1)\), at total volume \(K^{2+o(1)}\). For the dual rank-\(r\) positive kernel applied to ordinary boxes of volume \(O_r(P/N)\) in each small phase cell, the corresponding threshold is \(\rho<1/r\), at total frequency volume \(PK^{-2+o(1)}\).

For comparison, if one keeps only output divisibility and forbids the raw-class refinement, primes still improve (1) for that restricted collection of multipliers. In its notation \(k\ell=p\) forces either \(k=1\), with \(O(D\sqrt Q)\) primes for each \(d\) by the square progression, or \(\ell=1\), with \(O(D)\) by the norm. Thus at most \(D\sqrt Q\) primes in \((Q,2Q]\) are possible for an arbitrary step \(h\). This alone gives the intermediate exponent \(2r/(4r+1)\). The gain to (5) uses simultaneous ordinary congruences on the actual roots.

## Real affine charts, wrapped primal boxes, and a strengthened obstruction

The fixed-rank conclusion (5) also holds for real affine translations and generators in the primal chart, as long as each successful scalar is an actual integer cubic value. Indeed, writing \(v\) for its chosen integer digit vector, the finite consistent system \(s=t+d\cdot v\) has a rational solution. Select a maximal nonsingular minor of the matrix with rows \((1,v)\), set other generator coefficients to zero, and use Cramer's rule on independent rows. Its common denominator \(b\ge1\) has \(\log b\ll (r+1)\log(2r+2)+\log V\) by the columnwise Hadamard bound. For primes \(p\nmid b\,\mathrm{lc}(F)\) equal digits mod \(p\) again give equal ordinary outputs mod \(p\). This leaves the same supply of good primes at any polynomial \(Q\) with polynomial \(V\), in fixed rank, or even \(r\le O(\log V)\). For fixed rank, polynomial \(V\) can be assumed when proving (5), since \(n\le M\) makes the conclusion trivial if \(V\) is huge relative to \(M\). If the chosen \(Q\) grows slowly compared to \(\log V\), the fixed-rank claim already follows from \(n^{2+1/r}\le V\) or else \(\log V\ll_r\log n\ll_r Q\). A normalized digit vector determines the real readout difference, which is the integer \(h\) on any realized congruent pair. The same \(D\)-recovery applies.

There is a no-cost rectification of a wrapped primal box at a freely padded prime \(P\). Suppose \(s\equiv t+d\cdot v\bmod P\) for its actual integer values in a hull of width \(W\), without assuming an ordinary real readout. Subtract an integer close to the hull's lower end from the output and translate only the readout constant. Let \(k\) be the rational column rank of the matrix of \((1,v)\). Every \((k+1)\)-minor with the added output column is zero modulo \(P\), because this column is a combination of the digit and constant columns modulo \(P\), and the matrix without the output has rank at most \(k\) there. In absolute value such minors are at most \((r+2)^{(r+2)/2}(1+W)V\), by columnwise Hadamard and \(L_i\ge1\). Padding \(P\) above that bound forces every such minor to vanish over the integers. Hence a real and rational affine readout exists on all witnesses and (5) applies. Both arguments are on actual digit witnesses, without properness.

Finally, the previous comparison actually has normalized-difference recovery at every scale needed for (5). For every progression \(I\) of at most \(K\) terms, the sharper estimate in the growing-rank paragraph is \(|(S-S)\cap I|\ll_r K^\varepsilon\), since \(V\gg K^3\). For any fixed \(h\ne0\), apply this to \(h[1,K]\) and multiply by its \(O(\log K)\) output-difference multiplicity. It follows that the *unrestricted* triples \((s,s',q)\) with \(1\le q\le K\) and \(s-s'=qh\) have at most \(K^{o(1)}\) possibilities along the same diagonal growing-rank sequence. For a pure cubic and primes \(p\equiv2\bmod3\), each label also has a unique cube root in \(\mathbb F_p\), so the root-residue refinement exists prime by prime on that positive-density family. These local roots need not come from an ordinary integer of polynomial height. This identifies the remaining global arithmetic input required beyond both the finite-rank proof's local certification and its numerical recovery bound at the relevant multipliers.

## Fixed-rank dual transfer in one lattice

Let \(\mathcal Q\) be a proper frequency progression in \(\mathbb F_P\) with \(r\) nontrivial directions \(d_i\), lengths \(H_i\) and volume \(N\). Suppose the physical ordinary output hull has diameter \(W<P/2\), and \(N>W\). In the positive product Fejér estimate of [the wrapped-progression note](dual-large-values-and-wrapped-progression-exclusion-20261204.md), take the one-coordinate phase cells of widths at most \(c_r P/H_i\), where \(c_r>0\) is fixed sufficiently small. In each nonempty cell the integral witnesses have coordinates \((s,y_1,\ldots,y_r)\) satisfying \(y_i\equiv d_i s\bmod P\), with \(s\) in the physical hull. Removing any one witness puts the differences into the origin-centered box \(C\) of coordinate radii \(W,c_rP/H_1,\ldots,c_rP/H_r\) in the lattice
\[
 \Lambda=\{(s,y)\in\mathbb Z^{r+1}:y_i\equiv d_i s\bmod P\}.
\]
This lattice has determinant \(P^r\). Any \(r+1\) points in \(C\) have absolute determinant at most \((r+1)!W c_r^rP^r/N<P^r\), and their determinant is divisible by \(P^r\) if they are in \(\Lambda\). Thus \(\Lambda\cap C\) spans dimension at most \(r\). All of its elements inject into \(\mathbb F_P\) by \(s\), since \(2W<P\) and the \(y_i\) intervals have length less than \(P\). At every one of these residues the Fourier transform of \(1_{\mathcal Q}\) has modulus \(\gg_r N\); the product Dirichlet sums are individually large by the defining small phases. Properness and Parseval yield \(|\Lambda\cap C|\ll_r P/N\).

Here are details of the elementary lattice fact used to cover the cell. For a lattice in \(\mathbb R^m\) and a symmetric coordinate box \(C\), its intersection with \(C\) is contained in a progression of rank \(k=\dim\operatorname{span}(\Lambda\cap C)\) and volume \(O_m(|\Lambda\cap C|)\). Scale coordinates to make \(C\) the unit cube, and restrict the lattice to the spanned space. At each of \(k\) stages take a shortest nonzero vector in the current Euclidean lattice and project orthogonally to it. These projections are lattices because the shortest vector is primitive and extends to a lattice basis. Denote the successive shortest lengths by \(\ell_i\). Then \(\ell_i\le\sqrt m\) as the short generators of the span still span upon projection, and \(\ell_{i+1}\ge\sqrt 3\,\ell_i/2\), since the shortest projected vector can be lifted with component along the preceding shortest vector of magnitude at most \(\ell_i/2\). Lift the resulting triangular basis \(v_i\), reducing each component along earlier Gram–Schmidt vectors, from last to first, to at most half of the corresponding length by changing earlier integral coefficients. Thus \(|v_i|\ll_m\ell_i\). Back substitution shows that \(x=\sum a_iv_i\) with \(|x|\le\sqrt m\) satisfies \(|a_i|\ll_m1/\ell_i\): at each step use \(|a_i|\le\sqrt m/\ell_i+\frac12\sum_{j>i}|a_j|\) and \(\ell_j\gg_m\ell_i\). Conversely the independent sums with \(|a_i|\le c_m/\ell_i\) lie in the Euclidean unit ball by \(|v_i|\ll_m\ell_i\). Their number is \(\gg_m\prod_i(1+1/\ell_i)\). This proves the required progression-volume bound, including lower-dimensional intersections and rank zero.

Project that ordinary lattice progression back onto the \(s\) coordinate and restore the removed base point. Every small phase cell on the physical hull is thus contained in an ordinary scalar progression of rank at most \(r\) and volume \(O_r(P/N)\). No root information was used for this geometric step. Applying (5) in each cell and summing the product Fejér weights as in the linked note gives for the actual cubic exponential sum \(f\),
\[
             N^{-1}\sum_{\xi\in\mathcal Q}|f(\xi)|^2
             \ll_{F,r,\eta} M^\eta K\bigl(1+(P/N)^{r/(2r+1)}\bigr).
\]
This proves the earlier stated dual threshold and applies irrespective of which directions are shorter than \(W\). The condition \(N>W\) at the chosen minimum progression volume is available by free padding.

## How much of a near-optimal box must be in short directions

In any sequence with \(V=n^{2+o(1)}\), \(M=n^{O(1)}\), and \(n\) actual ordinary cubic values in the box, the product of any fixed number \(j\) of its side lengths is at most \(n^{1+o(1)}\), even if the total rank is unbounded. Indeed, if a selected product exceeds \(n^{1+\gamma}\), choose \(\delta>0\) with \(j\delta<\gamma/2\), and \(Q=\lfloor n^\delta\rfloor\). Then \(T_{2Q}\le(2Q)^j V/n^{1+\gamma}< n/6\) eventually, while only \(O(1/\delta)\) sides exceed \(Q\). Equation (6) yields \(n^2\ll D\,O_\delta(1)V/Q<n^2\), a contradiction on first budgeting the height loss. In particular, for every fixed \(\beta>0\), all sides \(L_i\ge n^\beta\) together have product at most \(n^{1+o(1)}\), since there are \(O(1/\beta)\) such sides. The remaining shorter sides must carry volume at least \(n^{1-o(1)}\). This constraint is stronger than divergence of the rank and does not require properness.

## Unconditional strict improvement on moment interpolation

Fix \(F\) and a height exponent \(C_0\). Uniformly over distinct actual outputs \(S\) of size \(K\to\infty\) with \(M\le K^{C_0}\),
\[
                         E_8(S)=o_{F,C_0}\bigl(K^4 E_4(S)\bigr).    \tag{7}
\]
Here \(E_4=E^+(S)\) denotes the ordinary two-versus-two energy; the eighth moment is the ordinary four-versus-four count. In particular \(E_8=o(K^6)\) on every family with \(E_4\ll K^2\). Statement (7) asserts no uniform fixed exponent in \(K\).

To prove it, suppose \(E_8\ge cK^4E_4\) along an infinite sequence with fixed \(c>0\). Use an arbitrarily padded prime \(P\), large relative to the output hull and with \(P/K^2\gg W\), and put \(f(\xi)=\sum_{s\in S}e_P(s\xi)\). At threshold \(\mu=(c/2)^{1/4}K\), the frequencies with \(|f|<\mu\) carry at most \(\mu^4 E_4\) of the normalized eighth moment. The entire set \(\Omega\) above the threshold therefore has size \(\asymp_c P E_4/K^4\), by \(|f|\le K\) for the lower bound and the fourth moment for the upper bound. The exact trace inequality before suppressing the fourth energy in [the dual note](dual-large-values-and-wrapped-progression-exclusion-20261204.md) reads
\[
 \frac{E^+(\Omega)}{|\Omega|^3}\ge
       \frac{\mu^8|\Omega|}{P K^4 E_4}\gg_c 1.
\]
The Balog–Szemerédi–Gowers theorem supplies \(\Omega'\subseteq\Omega\) of size \(\gg_c|\Omega|\) and doubling \(O_c(1)\). The Freiman–Green–Ruzsa theorem in abelian groups now places \(\Omega'\) in a coset progression of rank \(O_c(1)\) and size \(O_c(|\Omega'|)\), taken proper using the standard proper-progression form (or bounded-rank properization). The subgroup is trivial since \(E_4\le K^3\) and the ambient group has prime order. Write \(N\asymp_c P E_4/K^4\) for its volume. Since \(E_4\ge K^2\), \(P/N\ll_c K^2\), and \(N>W\) by free padding. Its mean-square Fourier amplitude is \(\gg_c K^2\) from \(\Omega'\). For its bounded rank \(r\), the preceding dual theorem bounds this same mean by \(O_{c,F,\eta}(M^\eta K^{1+2r/(2r+1)})\). Taking \(C_0\eta<1/(2r+1)\), or choosing \(\eta\) for the upper bound on the rank, gives a contradiction.

For the comparison families of growing rank, positive \(K^6\)-order in statements with fixed rank-dependent constants and \(K^{6-o(1)}\) along a growing-rank sequence differ at exactly the point used by the constant-parameter inverse theorem.

### Quantitative loss using the classical quantitative inverse bounds

The standard quantitative versions give an absolute \(c_*>0\) such that
\[
 E_8(S)\ll_{F,C_0} K^4E_4(S)(\log\log(10K))^{-c_*}.                \tag{8}
\]
Only crude dependencies are needed. For \(\theta=E_8/(K^4E_4)\), put \(t=1/\theta\). The polynomial Balog–Szemerédi–Gowers theorem gives doubling \(t^{O(1)}\) and relative size \(\gg t^{-O(1)}\) at this threshold. The classical quantitative Green–Ruzsa theorem for finite abelian groups gives rank polynomial in the doubling constant and logarithmic volume enlargement polynomial in it (its published rank is \(O(D_0^4\log(2D_0))\) for doubling \(D_0\)). The standard proper coset-progression form, or bounded-rank properization with enlargement \(r^{O(r^{O(1)})}\), preserves the conclusions \(r\ll t^{O(1)}\) and \(\log(N/|\Omega'|)\ll t^{O(1)}\). Below we only use these two coarse dependencies. If \(t\le(\log\log(10K))^{c_*}\), the resulting subgroup is trivial for large \(K\) since \(E_4\le K^3\); take \(P\) freely so \(N>W\).

For clarity the preceding arithmetic and geometry constants can all be bounded uniformly. The simultaneous normalized-pair recovery uses a fixed finite number of divisor and norm bounds for integers of height \(O_F(M^{O(1)})\); its total factor is at most \(\exp(O_{F,C_0}(\log K/\log\log(10K)))\) by the elementary maximum-order divisor estimate. The logarithm from counting primes is absorbed here. The ordinary rank-\(r\) box loss in the proof of (5), outside that divisor factor, is at most \(C_F^{r+1}\). In the dual transfer, one may take \(c_r=1/(10(r+1))\); Parseval costs \(\exp(O(r))\) and summing the product kernel costs \((O(r+1))^{O(r)}\). For the lattice lemma put \(m=r+1\) and \(\beta=2/\sqrt3\). The inequalities \(\ell_i/\ell_j\le\beta^{j-i}\) for \(j>i\) bound every reduced basis length by \(O(m\beta^m)\ell_i\), and back substitution bounds \(|a_i|\ell_i\) by \(\exp(O(m\log(2m)))\). Conversely one may take the coefficient radii of the lower bound as \(\ell_i^{-1}\exp(-O(m\log(2m)))\). Thus the progression enlargement contributes \(\exp(O(m^2\log(2m)))\), which is more precision than required.

The upper and lower means on the dual progression now imply, for some absolute exponent \(B\) and fixed implicit constants,
\[
 \frac{\log K}{2r+1}
 \ll_{F,C_0}\frac{\log K}{\log\log(10K)}+O_F((2t)^B).
\]
Indeed \(P/N\ll t^{O(1)}K^2\) and the lower mean is at least \(K^2\exp(-O((2t)^B))\); the very same power in \(t\) after enlargement also absorbs the geometry constants because \(r\ll (2t)^B\) for an absolute exponent. With \(L=\log\log(10K)\) and \(t\le L^{c_*}\), choose \(c_*\) so small that \(r\ll L^{1/2}\). The displayed inequality is impossible for large \(K\). This proves (8) with no claimed optimized exponent. The original divisor loss in \(E_4\ll K^2M^{o(1)}\) can still exceed this iterated-logarithmic saving.
