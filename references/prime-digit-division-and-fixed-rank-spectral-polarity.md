# Prime digit division and fixed-rank spectral polarity

Let \(F(x)=x^3+\lambda x\) on its positive increasing integer tail. The actual support \(A\) has size \(K\) and height \(O_F(M)\). Write \(S=F(A)\), and let \(D=O_{F,\eta}(M^\eta)\) have its usual adjustable exponent. All primal progressions below contain actual integer output values, and every modular Fourier estimate is for the original actual \(f(\xi)=\sum_{s\in S}e_P(s\xi)\).

## 1. Prime dilation has a square-root budget

For each nonzero integer \(h\) and \(Q\ge2\), the number of actual ordered pairs \((a,b)\) and primes \(q\in[Q,2Q]\) with
\[
 F(a)-F(b)=qh
\]
is \(O(D\sqrt Q)\). Reverse orientation if needed and put \(g=a-b>0\). Since \(g\mid qh\) and \(q\) is prime, either \(g\mid h\) or \(q\mid g\) and \(g/q\mid h\). These cases allow primes dividing \(h\) as well.

In the first case enumerate the divisor \(g\mid h\). The identity
\[
 3(a+b)^2=4(h/g)q-g^2-4\lambda
\]
puts \((a+b)^2\) in an affine progression of \(O(Q)\) terms, after removing at most a factor of three. A square in an affine progression with integer step \(c>0\) has its square root in divisor-many residue classes modulo a common modulus at least \(\sqrt c\). Indeed for \(p^e\Vert c\) one factors the polynomial \(T^2-b\) over \(\overline{\mathbb Q}_p\); each solution is within valuation \(e/2\) of a root, so any two solutions assigned to that root agree modulo \(p^{\lceil e/2\rceil}\). CRT gives the assertion. The arc of nonnegative square roots of a real interval of length \(O(cQ)\) has length \(O(\sqrt{cQ})\), so there are \(O(D\sqrt Q)\) actual midpoints. Each one determines \(a,b\) and then \(q\).

In the second case enumerate \(g_0=g/q\mid h\). The cofactor \(a^2+ab+b^2+\lambda=h/g_0\) is fixed. Its positive definite quadratic part has divisor-many representations by the Eisenstein norm, independent of \(q\). Here the fixed norm is nonzero at all actual hits, and every modulus and target arising from the fixed readout \(h\) has polynomial height. This also proves the divisor-sized bound for the restricted branch \(q\mid a-b\), even for arbitrary positive multipliers if their raw divisibility is imposed.

## 2. Fixed-rank primal containers

Let \(n\) distinct true output values lie in an ordinary \(d\)-generator progression of parameter volume \(\mathcal V=\prod_{i=1}^d L_i\), with integer generators and lengths \(L_i\ge1\). Properness is unnecessary. Choose one parameter tuple for each true value. Fix \(Q\) with
\[
 R_Q=\prod_i\min(2Q,L_i)\le n/6.
\]
For each prime \(q\in[Q,2Q]\), group the chosen tuples by digit residues modulo \(q\). Each class fixes the actual value of \(F(a)\bmod q\), so it splits into at most three actual raw residue classes modulo \(q\). This uses that \(F\) remains a nonconstant cubic as a polynomial modulo every prime. Cauchy gives at least \(n^2/(6R_Q)\) ordered off-diagonal pairs after refining to both the same digit residues and the same raw residue. Divide their digit difference by \(q\). The resulting integer vectors lie in a box of size at most
\[
 B_Q=\prod_i\left(1+2\left\lfloor (L_i-1)/Q\right\rfloor\right).
\]
For each such vector the linear readout \(h\) is fixed and is nonzero on any actual pair that produced it. Crucially \(q\mid a-b\) by the raw refinement, so its entire prime-multiplier fibre costs \(O(D)\) by the native branch of Section 1. The number of primes in the interval is \(\gg Q/\log(2Q)\). Because
\[
 R_Q B_Q\le 5^{d_{\rm act}}\mathcal V,\qquad
 d_{\rm act}=\#\{i:L_i>Q\},
\]
comparison gives
\[
 n^2\frac{Q}{\log(2Q)}\ll D 5^{d_{\rm act}}\mathcal V. \tag{1}
\]
In particular, choosing \(Q\) a sufficiently small constant times \(n^{1/d}\) and absorbing the logarithm into \(D\) gives
\[
 n^{\,2+1/d}\ll D C^d \mathcal V. \tag{2}
\]
If \(n^{1/d}\) is bounded, the same inequality is immediate from \(n\le\mathcal V\) with \(C^d\) enlarged. The raw refinement improves the saving in a volume-\(K^2\) container to \(K^{1/(2d+1)}\). For pure cubes one can instead take primes \(q\equiv2\bmod3\): the cubic residue map is a permutation, and the raw refinement is automatic. Formula (1) can still save for growing formal rank when the total volume of small digits is low enough that \(R_Q\le n/6\) for a fixed-power \(Q\).

## 3. Polarity of an arbitrary proper modular GAP

Let \(P\) be prime and large enough that \(S\) lies in a real interval of length \(V<P/10\) and integer orthogonality has no output wrap. Take an arbitrary proper modular progression
\[
 \Pi=\xi_0+\left\{\sum_{i=1}^r q_i j_i:0\le j_i<H_i\right\}\subset\mathbb F_P,
 \qquad N=|\Pi|=\prod_i H_i .
\]
The residues \(q_i\) are arbitrary. A trivial coordinate of length one may be omitted. There is no lower bound on the remaining lengths. Write
\[
 a_r=\frac{r+1}{2(r+1)+1}.
\]
Then
\[
 \frac1N\sum_{\xi\in\Pi}|f(\xi)|^2
 \ll D C_r K (P/N)^{a_r},\qquad
 C_r\le \exp(O((r+1)^2\log(r+2))).                       \tag{3}
\]

Use a positive Fejér majorant separately in each parameter, allowing the phase \(\xi_0\) by absolute values only after expansion. The normalized mean-square upper bound is a constant to the \(r\)-th power times
\[
 \sum_{s,t\in S}\prod_i(1+H_i\|q_i(s-t)/P\|)^{-2}.
\]
Fix \(t\) and cut each dual residue circle into bins of length at most \(cP/H_i\), with \(c>0\) an absolute small constant. The product weights are summable by \(C^r\) over the bins. Therefore the displayed sum is at most \(C^r K U\), where \(U\) is the largest number of actual \(S\)-values in any joint dual bin. The proof now bounds such a bin, without individual long-direction assumptions.

If the bin is occupied, choose one actual \(s_0\) in it. Represent \(q_i s\bmod P\) by the integers in that bin, subtract the chosen point, and lift the differences into the ordinary integer lattice
\[
 \Lambda=\{(d,y_1,\dots,y_r)\in\mathbb Z^{r+1}:
                          y_i\equiv q_i d\bmod P\}.
\]
All lifted differences are in the symmetric box \(B\) given by \(|d|\le V,\ |y_i|\le cP/H_i\). If the dual bins cross a modular endpoint, take representatives in the corresponding lifted interval before subtracting. Every lattice point of \(B\) has a distinct \(d\bmod P\), since \(2V<P\) and the \(y_i\)-intervals each have length less than \(P\). Properness factors \(\widehat{1_\Pi}(d)\) as the product of the \(r\) Dirichlet sums, up to a unit phase. When \((d,\boldsymbol y)\in B\), the phases in each factor all lie in a short fixed arc, so \(|\widehat{1_\Pi}(d)|\ge c_0^r N\). Parseval gives
\[
 |\Lambda\cap B|\le C^r P/N.                           \tag{4}
\]

For clarity, the fixed-dimensional lattice-to-progression step is elementary. In the real span \(E\) of \(\Lambda\cap B\) restrict to \(\Lambda'=\Lambda\cap E\), and let \(d_0=\dim E\le r+1\). The case \(d_0=0\) is a singleton. Otherwise use successive minima \(\lambda_i\le1\) of \(B\cap E\) with respect to \(\Lambda'\), and independent vectors \(v_i\in\lambda_i B\). Minkowski's second theorem gives \(\det\Lambda'\ge 2^{-d_0}\operatorname{vol}_{d_0}(B\cap E)\prod_i\lambda_i\). For \(d_0\) vectors in \(B\cap E\), their signed cross-polytope gives absolute determinant at most \(d_0!2^{-d_0}\operatorname{vol}_{d_0}(B\cap E)\). Thus the sublattice generated by the \(v_i\) has index at most \(d_0!\). In each occupied coset choose a representative in \(B\). A difference from it lies in \(2B\), and Cramer's rule bounds its integer coefficient along \(v_i\) by \(2d_0!/\lambda_i\). It follows that \(\Lambda\cap B\) is covered by at most \(d_0!\) translates of an ordinary integer GAP of dimension \(d_0\) and volume \(C_{d_0}\prod_i\lambda_i^{-1}\). Conversely, integer combinations with \(|n_i|\le1/(d_0\lambda_i)\) lie in \(B\), giving \(|\Lambda\cap B|\ge d_0^{-d_0}\prod_i\lambda_i^{-1}\). The constants have the claimed growth.

Project these ordinary GAPs onto the first, physical integer coordinate, then add back \(s_0\). The projection can be nonproper or have zero generators, which does not hurt (1) or (2). The actual \(U\) cubic values in the dual bin are therefore covered by \(C_r\) ordinary integer progressions of rank at most \(r+1\) and parameter volume \(C_rP/N\). Equation (2) bounds \(U\ll D C_r(P/N)^{a_r}\). This proves (3), including the balanced coarse comb of rank two where the earlier individual long-direction argument did not apply.

In fact \(N\gg_r V\) always lowers the rank to at most \(r\). The full lattice \(\Lambda\) has index \(P^r\) in \(\mathbb Z^{r+1}\), and any \(r+1\) points of \(B\) have determinant at most \((r+1)! V c^r P^r/N\), by the coordinate bounds and Leibniz's formula. If the volume condition holds, this is strictly below \(P^r\), so the determinant is zero. There is a separate exact redundancy: if a representative integer \(q_i\) satisfies \(|q_i|V+cP/H_i<P\), the lifted relation \(y_i\equiv q_i d\bmod P\) is the equality \(y_i=q_i d\) on \(B\). In particular the usual analytic-thickness coordinate \(q_i=1\) also lowers the primal rank to at most \(r\), even without a lower bound on \(N/V\). In (3) and the cover estimates one can everywhere use \(d/(2d+1)\) when \(d\) is a common better upper bound on this actual lattice span dimension.

As a variant, if the modular parameter representation has multiplicity at most \(T\), use the function counting parameter representations in place of \(1_\Pi\) and write \(N\) for the parameter volume. Its Parseval energy is at most \(PTN\). The argument proves the same bound for the parameter-weighted average with \(P/N\) replaced by \(PT/N\), and hence upper-bounds the unweighted high-value coverage as well. This is useful only when the multiplicity loss is sufficiently small.

## 4. The cover exponent

For threshold \(\mu=K^{1-\omega}\), (3) implies
\[
 \#\{\xi\in\Pi:|f(\xi)|\ge\mu\}
\ll D C_r K^{-1+2\omega}P^{a_r}N^{1-a_r}.
\]
Thus \(J\) arbitrary proper modular GAPs of ranks at most \(r\) and total volume \(\mathcal L\) cover at most
\[
 D C_r K^{-1+2\omega}P^{a_r}J^{a_r}\mathcal L^{1-a_r}
\]
actual large frequencies, by concavity. If the near-extremal large set has size at least \(P K^{-2-\gamma}\) up to height losses, and \(\mathcal L\le P K^{-2+\beta}\), the covered fraction is at most
\[
 D C_r J^{a_r}K^{-(1-2a_r)+2\omega+\gamma+(1-a_r)\beta}.
\]
For every fixed \(r\), this rules out a cover with \(J\le K^{1/(r+1)-\delta}\) when the losses are sufficiently small in terms of \(\delta\). With \(N\gg_r V\), take \(a_r=r/(2r+1)\), improving the menu threshold to \(J\le K^{1/r-\delta}\). For a mixed cover, progressions with \(N\ll_r V\) contribute trivially at most \(C_r J V\) before this stronger bound is applied to the others. This term is smaller than the genuine large set when \(P\gg_r V K^{3+\nu}\) and the near-extremal losses and menu exponent are as above. The same bounds rule out one fixed-rank GAP of near-critical volume with appreciable density of the actual Fourier large values. Taking rank to infinity shrinks \(1-2a_r\) to zero, and no uniform cover of fixed rank is supplied by BSG with a small fixed power doubling loss.

The primal and dual cover reformulations now agree at bounded rank. An unrestricted saving still needs a mechanism that either forces a bounded-rank efficient cover, yields prime-division collisions at a polynomial scale without the full coordinate-residue cost, or accesses further arithmetic of actual integer cube roots in the growing-rank configuration.
