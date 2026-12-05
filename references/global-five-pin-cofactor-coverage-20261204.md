# Global coverage bound for cofactor divisors supplied by five original pins

Let \(A\) be a set of \(K\) distinct positive integer roots of height \(O(M)\) on the injective tail of the fixed centered cubic \(F(x)=x^3+\lambda x\). Write \(E=E_8(F,A)\) for the ordinary ordered moment, and use \(D=O_{F,\eta}(M^\eta)\) with arbitrarily adjustable exponent. Work on eight-distinct ordered collisions. Sign the marked roots \(x,y\) according to their slots, so \(B(x,y)=x^2-xy+y^2+\lambda\), and write \(L(v)=3v^2+4\lambda\). Pin \(x\) and any four original coordinates away from \(y\). The remaining two coordinates after \(y\) is also fixed have at most \(D\) completions by the nonzero binary bound. A cross difference is nonzero by distinctness, and same-side sums are nonzero on the positive tail.

For an original cubic \(a t^3+b t^2+c t+d\) with \(a\ne0\), use \(x=\operatorname{sgn}(a)(3at+b)\) and \(\lambda=9ac-3b^2\). The affine change in the output has its constant canceled in the four-versus-four equation, and raw heights change by a fixed factor. Roots before the centered positive tail have boundedly many choices. Their rows cost \(DK^5\) by fixing an exceptional root and five others and leaving two same-side roots. Even at a zero residual on the entire centered input domain at least one member of any zero-sum pair belongs to the bounded exceptional set, and fixing it leaves at most three other roots. Marking the original frozen conditions only restricts the counted rows.

At each five-pin record \(P\), specify any \(J\ge1\) nonzero integers \(C_i(P)\) of uniformly polynomial height. The rule may depend on the whole support and on the full five-tuple. Let \(N\) count rows satisfying, for at least one \(i\),
\[
 \gcd(B(x,y),C_i(P))\ge Q,
 \qquad \gcd(B(x,y),L(x)),\ \gcd(B(x,y),L(y))<R,
\]
where \(Q,R\ge1\). Set \(H=1+M\sqrt R/Q\). For every real \(1\le T\le K\),
\[
 N\ll D\bigl(JK^5T+E^{3/4}H^{1/4}K^{5/2}T^{-3/2}\bigr).                 \tag{1}
\]
In particular, for \(1\le H\le K^2\) and \(1\le J\le K^2\), the ordinary bound \(E\le DK^6\) gives
\[
 N\ll D K^6 J^{3/5}(H/K^2)^{1/10}.                                    \tag{2}
\]
Use \(T=(K^2 H^{1/4}/J)^{2/5}\) in (1). With no discriminant restrictions add
\[
 D K^5+D E^{3/4} K(1+M/\sqrt R)^{1/4}                                 \tag{3}
\]
by the two orientations of the [square-root discriminant mask](localized-pair-deletion-and-coprime-taxicab-factors-20261204.md#the-square-root-discriminant-mask-and-recovery-from-only-the-cofactor-modulus).

For example, at \(M\asymp K^2\), \(Q=K^\sigma\), \(0<\sigma\le2\), and fixed \(J\), choose \(R=K^{4\sigma/7}\). The number of all hits, including both exceptional masks, is at most \(D K^{6-\sigma/14}\). Thus in a family of \(K^{6-o(1)}\) true rows every such rule covers a power-saving fraction for fixed \(\sigma\). This applies to any fixed number of rules and any choices of which slots to pin since the number of slot patterns is bounded. Each rule may, for example, use as its inputs all true roots produced by finitely many switches confined to the pinned slots: prescribing one finite switch pattern gives a divisor-sized number of lists of switched pinned values, since every pair level is known and nonzero. More generally, if \(J\le K^j\) with \(j<\sigma/6\), taking \(R=K^r\) with \(0<r<2(\sigma-6j)\) still gives a fixed power saving via (2)–(3) at critical height. The result is a quantitative limit on supplied-modulus coverage. A direct positive-mass transfer from the genuine switched replacement of an unpinned root remains unestablished.

## Exact congruence classes, including the prime 2

For a witnessed divisor \(q\mid B(x,y)\), apply the square-root congruence with modulus \(4q\):
\[
                  (2y-x)^2\equiv-L(x)\pmod{4q}.                         \tag{4}
\]
This is equivalent to \(q\mid B(x,y)\). At \(p^e\parallel 4q\), if \(p^e\mid L(x)\), the possible \(t=2y-x\) form the single class \(0\bmod p^{\lceil e/2\rceil}\). Otherwise a solution requires \(v_p(L(x))=2a<e\), and \(t=p^a t_0\) where \(t_0\) is a unit solving \(t_0^2\equiv-L(x)/p^{2a}\bmod p^{e-2a}\). Odd primes have at most two such roots, and 2 has at most four. For the latter assertion, fix one unit root \(u\). For any other \(v\), one of \(v-u,v+u\) has 2-adic valuation one, unless the modulus has exponent at most two, which can be checked directly. Then \(v\equiv\pm u\bmod 2^{e-2a-1}\). The lifted \(t\)-classes here have the single common step \(p^{e-a}\). Combining the local classes gives at most \(4^{\omega(4q)}\) classes of \(t\) modulo a single \(s\ge4q/\sqrt{\gcd(4q,L(x))}\). The congruence \(2y-x\equiv t_0\bmod s\) either has no solutions or is one exact class modulo \(m=s/\gcd(2,s)\). In particular,
\[
                   m\ge q/\sqrt{\gcd(q,L(x))},\qquad q\mid m^2.        \tag{5}
\]
For the divisibility, the local exponent of \(s\) is at least \(\lceil e/2\rceil\) for each prime. At 2 the exponent of \(4q\) is \(v_2(q)+2\), so the possible loss of one power in passing from \(s\) to \(m\) still leaves \(v_2(m)\ge\lceil v_2(q)/2\rceil\). This use of \(4q\) ensures that every integer in a selected class is an exact solution.

If \(y_*\equiv y\pmod m\) is any member of this class, then \(q\mid B(x,y_*)\) and
\[
   \gcd(q,L(y_*))=\gcd(q,(2x-y_*)^2)=\gcd(q,(2x-y)^2)=\gcd(q,L(y)).      \tag{6}
\]
For the middle equality at \(p^e\parallel q\), the two linear arguments agree modulo \(p^{\lceil e/2\rceil}\), using \(q\mid m^2\). Their valuations below \(\lceil e/2\rceil\) therefore agree, and all larger valuations yield \(p^e\) in the two square gcds. The outer equalities use the respective cofactor congruences. Thus a representative from the residue class inherits the reverse discriminant bound even if it belongs to no selected collision with that particular anchor.

## Counting with global residue occupancy

Assign each counted row one witness \((q,m,r)\) with \(q\ge Q\), \(q\mid C_i(P)\) for an eligible \(i\), and \(y\equiv r\bmod m\) one of the exact classes above. Each pin record permits at most \(DJ\) witnesses by the divisor bound and (4). Group rows by their record and witness. A group with fewer than \(T\) distinct values of \(y\) costs at most \(DT\), by binary completion. Their aggregate is at most \(DJK^5T\).

For the other groups write \(n_{m,r}=|\{y\in\pm A:y\equiv r\pmod m\}|\), using just the fixed sign of the marked slot. Then \(n_{m,r}\ge T\). Replacing \(T<2\) by \(2\) increases the first term in (1) by at most a factor of two and decreases the second, so assume \(T\ge2\). Every class with \(n_{m,r}\ge2\) is charged to distinct pairs of actual roots, whose nonzero difference has divisor-sized multiplicity. Consequently
\[
 \sum_{m,r:n_{m,r}\ge T} n_{m,r}^2\ll DK^2,
 \qquad \sum_{m,r:n_{m,r}\ge T}\sqrt{n_{m,r}}\ll D K^2/T^{3/2}.       \tag{7}
\]
There are only \(D\) candidates for \(q\) per such class by \(q\mid m^2\) and \(m\mid y-y'\) for two distinct members.

For each fixed \((q,m,r)\) in these groups, choose one actual root \(y_*\) in the class. For every anchor \(x\) of any row in the groups, (6) puts \(x\) in the exact cofactor congruence \(q\mid B(x,y_*)\) with \(\gcd(q,L(y_*))<R\). By (4)–(5), applied with \(x,y\) exchanged, the anchor support lies in at most \(D\) classes with step at least \(q/\sqrt R\). The target lies in a single class with step at least \(q/\sqrt R\). The [parameter-difference estimate](parameter-difference-bound-for-true-cubic-output-traces-20261204.md) and the \(L^8\) triangle inequality give localized eighth-root norms at most \(D H^{1/8}\sqrt K\) and \(D H^{1/8}\sqrt{n_{m,r}}\) for the anchor and target. Each residue class is parametrized by integers in an interval of length \(O(H)\), and the actual cubic is a polynomial in that parameter. Using the unrestricted norm on each of the other six slots, Hölder bounds all rows for this witness by \(D E^{3/4} H^{1/4}\sqrt{K n_{m,r}}\). Summing with (7) proves the second term of (1).

A finite enumeration at \(\lambda=-11,-7,-1,0,1,4,9\), \(-17\le x\le17\), and \(1\le q\le160\) verified the exact classes, both inequalities in (5), and invariance of the reverse gcd in (6) over 39,200 triples \((\lambda,x,q)\). There were 65,594 classes and 69,038 valid residues when each test used the least common multiple of \(m\) and \(q\) as its period.

## Application to every other original pair key

At \(M\asymp K^2\), for each of the 28 original pair positions \(e\) write \(v_e=h_e B_e\), with \(h_e\) its signed raw width. If \(e\ne f\), choose the unpinned endpoint of \(e\) in \(e\setminus f\), pin the other endpoint and both slots of \(f\), and fill out to five original pins arbitrarily. This gives the actual nonzero integer \(C(P)=v_f\). Formula (2) with (3) bounds the true rows with \(\gcd(B_e,v_f)\ge K^\sigma\) by \(D K^{6-\sigma/14}\). Taking the union proves the same bound for any such pair of positions, disjoint or overlapping. In particular, every direct transfer of a fixed-power cofactor divisor to another original signed pair key is confined to a power-saving subfamily. The native key of the original marked pair itself contains both endpoints and is excluded by this argument.

For \(\gcd(h_e,h_f)\) with \(e\ne f\), use the same pinning and the witnessed linear congruence \(y\equiv-x\pmod q\) for \(q\mid h_e\). In the counting proof take \(m=q\) and \(H=1+M/Q\), with no discriminant restrictions. For any chosen representative \(y_*\) the anchors satisfy \(x\equiv-y_*\pmod q\), yielding the same norm bound. Thus these large gcds cost \(D K^{6-\sigma/10}\) at critical height. For \(\gcd(h_e,B_e)\) use the [same-edge mask](localized-pair-deletion-and-coprime-taxicab-factors-20261204.md#large-common-divisors-of-two-fixed-squarefree-observations). When \(\lambda\ne0\), its bound at \(Q=K^\sigma\) is \(D K^{6-\sigma/4}\); for pure cubes, raw gcd deletion at a square-root threshold yields \(D K^{6-\sigma/8}\). Hence outside \(D K^{6-\sigma/14}\) rows, **all 56 original linear and quadratic factor positions have pairwise gcd less than \(K^\sigma\)**, for fixed \(0<\sigma\le2\). This is an initial deletion on ordinary true rows and does not use entropy conditioning.

For each of the 56 absolute factors \(b_i\) in a surviving row, retain at each prime only the exponent \((v_p(b_i)-\max_{j\ne i}v_p(b_j))_+\). At most one position keeps a given prime. The factor lost from position \(i\) is \(\operatorname{lcm}_{j\ne i}\gcd(b_i,b_j)\), at most \(K^{55\sigma}\). If the [close-root mask](localized-pair-deletion-and-coprime-taxicab-factors-20261204.md#short-blocks-and-marked-pairs-across-a-sparse-graph-of-blocks) also enforces separation \(K^{2-\delta}\) in the raw roots, the retained pairwise coprime factors have respective size \(\gg_F K^{2-\delta-55\sigma}\) and \(\gg_F K^{4-2\delta-55\sigma}\). Indeed every signed width has magnitude at least the difference of the two unsigned positive roots, and \(B_e\ge h_e^2/4+\lambda\). Since \(\sigma,\delta>0\) are fixed and \(D\) is adjustable, the combined deletions are \(O(K^{6-c})\) for any \(c<\min(\sigma/14,\delta/4)\). In particular they cost \(o(E)\) under the original logarithmic hypothesis \(E\ge K^6/\log^b(2K)\) of [stable-core peeling](trimmed-pair-weights-and-stable-taxicab-switching-core-20261204.md). Both masks can therefore be applied before peeling, so every row of the surviving stable core obeys them.

There is also a cross-row upper bound when the genuine target key is determined to divisor-level multiplicity by five initial pins. For instance, prescribe a bounded switch pattern and a final pair \(f\). Trace its two slots backwards, adding the other slot of each switching edge when the current tracked set meets that edge. If the resulting set of original slots and the original anchor \(x\) fit into five pins excluding \(y\), all compatible final keys have at most \(D\) choices from those pins. Generate candidates forward using the ordinary nonzero binary divisor bound at each switch needed by the backwards trace. An overlap with the other original endpoint of the source pair can alternatively be handled by interchanging which endpoint to pin. Use the candidate final keys as \(C_i(P)\) in (1). The fixed-dictionary exponent at critical height continues to hold with an adjustable \(D\) for divisor-sized dictionaries, by choosing its exponent sufficiently small. Counting histories as well as original rows costs one more divisor loss. This includes genuine rematchings after switches confined to pinned slots. The argument leaves open histories in which recovering the target key requires both initial source endpoints or more than five initial slots.

## Algebraic projection of the cofactor-zero locus

There is no nonzero polynomial in the five pins that vanishes identically when the eight-slot collision equation and \(B(x,y)=0\) hold over an algebraically closed field of characteristic zero. In signed coordinates, prescribe all five pins arbitrarily, choose a root \(y\) of the monic quadratic \(B(x,Y)\), and use \(F(y)=-F(x)\). Prescribe either remaining root arbitrarily and solve for the last using a monic cubic. Hence the projection onto the five pins is surjective. Prescribing finitely many switch witnesses by their pair-key equations alone does not change that projection: each new pair is obtained by prescribing one free root and solving a monic cubic for the other. This only concerns the equations considered algebraically. It does not give simultaneous lifts to integer switches with frozen guards. It gives a precise limit on eliminating free variables from the collision and switch equations alone to force a polynomial in the pins.
