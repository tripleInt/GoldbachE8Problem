# Private true secant denominators and linear-sized rank on a genuine Mahler grid

Use the [positive Mahler support](linear-triple-fibre-frozen-example.md) with \(F(x)=x^3\), height \(M\asymp p^4\), size \(K\asymp p\), and whole-support \(E_8\ll D K^5\). Here \(p\) runs through large primes, \(D=C_\eta M^\eta\) is adjustable, \(T=p^4\), \(L=1000\), and \(i,j\) lie in \(I_p=[p/5,0.21p]\cap\mathbb Z\). With
\[
w(x)=(9x^4,\ 3x-9x^4,\ 1-9x^3),\qquad H(w(x))=1,
\]
consider the actual rows
\[
U_i=(LT,Tw(i/p)),\qquad V_j=(T,LTw(j/p)).
\]
They have shifted positive triple levels and one common full output, and meet all frozen guards by the ranges in the support note. Write
\[
A(x,y)=\sum_{\ell=1}^3 w_\ell(x)^2 w_\ell(y).
\]
For \(x=i/p,y=j/p\), the leading and the linear coefficients of the cubic along the segment are
\[
B_{ij}=p^{12}B(x,y),\quad
C_{ij}=p^{12}C(x,y),
\]
where the integral polynomials are
\[
B(x,y)=3L[(A(x,y)-1)-L(A(y,x)-1)],\qquad
C(x,y)=3[L^2(1-L)-1+L A(x,y)] .
\]
Both have total degree at most twelve. The formula for \(B\) is the expansion in the [leading-factor note](frozen-shifted-array-private-leading-factors.md). For \(C\) use the derivative \(3\sum_\ell U_\ell^2(V_\ell-U_\ell)\) and the Mahler identity. Their diagonal values are
\[
B(x,x)=0,\qquad C(x,x)=-3(L-1)^2(L+1)\ne0.
\]
Also \((x-y)^2\mid B(x,y)\), as in the leading-factor note.

## Large private parts survive in the reduced denominators

For fixed \(m\ge1\) and \(0<\sigma<1\), sample \(m\) source and \(m\) target indices independently from \(I_p\). For a proportion \(1-o(1)\) of those arrays, every reduced denominator of the actual third-point parameter \(t_{ij}=C_{ij}/B_{ij}\) has a divisor greater than \(K^{1-\sigma}\), coprime to every other reduced denominator in the array.

Indeed, apply the exact private-factor proof in the [leading-factor note](frozen-shifted-array-private-leading-factors.md), which obtains its private parts directly as divisors of \(|i-j|\) outside a specified polynomial-height prime set. Enlarge that set by the primes of \(3(L-1)^2(L+1)\). For \(q\mid i-j\) outside this set, \(q\ne p\), the two rational parameter values are equal modulo \(q\). Therefore
\[
C_{ij}\equiv -3p^{12}(L-1)^2(L+1)\not\equiv0\pmod q.
\]
The \(q\)-power in the private factor is thus not canceled at all in \(C_{ij}/B_{ij}\). Since it is genuinely coprime to each other \(B_{kl}\) of the array, it is also coprime to the other reduced denominators. Nongeneric edges \(B=0\), \(C=0\), or \(B=C\) have probability \(O(1/p)\) for any prescribed edge, by a bounded-degree polynomial on the two-dimensional parameter grid: each polynomial is nonzero by the diagonal values and nonzeroness of \(B\). This does not change the proportion for fixed \(m\).

## The same tame support has a matrix of rank proportional to its size

Write \(t(x,y)=C(x,y)/B(x,y)\), the rational parameter function, and allow only entries with \(B C(B-C)\ne0\). For this support there is a genuine submatrix of size \(\gg K\) by \(\gg K\), all entries allowed, of full rank. In particular the rank cannot be bounded by a fixed constant on every single output even when the entire support obeys the desired fifth-power estimate.

To prove it, first let \(x_1,\ldots,x_m\) be independent indeterminates over \(\mathbb Q\). The rational functions \(t(x_i,y)\) of \(y\) over \(\mathbb Q(x_1,\ldots,x_m)\) are linearly independent. Indeed \(t(x_i,y)\) has a pole at \(y=x_i\), since \(B(x_i,x_i)=0\) and \(C(x_i,x_i)\ne0\). For every \(k\ne i\), \(B(x_k,x_i)\) is a nonzero element of the coefficient field because the two indeterminates are independent and \(B\) is a nonzero polynomial. Thus none of the other functions has a pole there. This proves independence. Equivalently, in the determinant of \((t(x_i,y_j))_{i,j=1}^m\), the product of the principal pole terms at \(y_j=x_j\) for every \(j\) comes only from the diagonal permutation. In particular the determinant is a nonzero rational function of the \(2m\) variables.

Clear denominators by multiplying the determinant by \(\prod_{i,j} B(x_i,y_j)\). The resulting nonzero polynomial has degree at most \(12m\) in each separate variable: a term replaces one denominator factor in every row and column by a numerator of the same degree bound. Further multiply by
\[
\prod_{i,j} B(x_i,y_j)C(x_i,y_j)(B(x_i,y_j)-C(x_i,y_j)).
\]
The polynomial remains nonzero, with degree at most \(48m\) in each variable separately. A nonzero polynomial of degree less than \(n\) in each variable cannot vanish on a Cartesian grid of \(n\) distinct field elements on each axis. This follows by univariate interpolation, applied one variable at a time. Take \(m=\lfloor |I_p|/50\rfloor\) and use the grid \(I_p/p\) in all variables. There is a choice where the polynomial is nonzero; it supplies a full-rank matrix with no forbidden entry. A repeat within the chosen source indices or within the chosen target indices would duplicate rows or columns, so each side is automatically distinct.

For fixed \(m\), both the private denominator construction and full rank hold jointly with probability \(1-o(1)\): after clearing denominators the nonzero polynomial has total degree \(O(m^2)\), and the root bound for a polynomial on the grid gives an \(O(m^2/|I_p|)\) exceptional probability. This shows that large private true denominators and even linear rank on a single shifted cubic level are compatible with the fifth-power bound. A proof using these features has to take account of the number and coupling of different actual output levels.

## A quadratic amount of denominator can survive even in the determinant

For any fixed \(m\ge1\) and \(0<\sigma<1\), in a proportion \(1-o(1)\) of the sampled \(m\times m\) arrays the reduced denominator of the determinant of the true secant parameters exceeds
\[
K^{2(1-\sigma)m^2}.
\]
This holds on the same support whose total ordinary eighth energy is \(\ll DK^5\). The assertion is for fixed \(m\) as the support grows; no uniformity in a growing determinant size is needed for this obstruction.

For a chosen cell \((i,j)\), start with the large part \(h\) of \(|i-j|\) used in the private-factor construction, before removing primes shared by other cells. Besides the previously excluded constants, remove the content primes of a fixed polynomial \(N_{m-1}\) that is the nonzero cleared numerator of the generic size-\((m-1)\) determinant of \(t(x,y)\). Such a polynomial exists by the pole argument above, and is a fixed integer polynomial for fixed \(m,L\). For \(m=1\) set \(N_0=1\). The extra finitely many primes do not affect the size of the remaining part after rebudgeting \(\sigma\).

Condition on the two cell indices. For each prime \(q\mid h\), the cofactor of this cell uses neither of the two pinned arguments: its \(2m-2\) variables are the independent indices in the remaining source rows and target columns. Modulo \(q\), \(N_{m-1}\) is a nonzero polynomial since its content primes have been excluded. The probability it evaluates to zero is \(O_m(1/q+1/p)\), by the elementary multivariate root bound for independent variables with maximum residue mass \(O(1/q+1/p)\). The same bound for a prime appearing in any other cell's \(B\) was proved in the leading-factor construction. The conditions do not have to be independent; sum their failure probabilities.

Remove from \(h\) all primes failing either condition. As in the leading-factor note, the expected logarithmic loss is \(o(\log h)\), since the small primes have been removed. Markov and the finite union over \(m^2\) cells give, with probability \(1-o(1)\), divisors \(h_{ij}>K^{1-\sigma}\), all pairwise coprime, such that for each prime \(q\mid h_{ij}\) the other matrix entries are \(q\)-integral and the cofactor of cell \((i,j)\) is a \(q\)-adic unit. Here one may start using \(\sigma/2\) in the initial private-factor construction to leave room for the additional logarithmic loss.

If \(q^e\mid h_{ij}\), then \(q^{2e}\mid B_{ij}\) by \((i-j)^2\mid B_{ij}\), while \(C_{ij}\) is a unit. Expand the determinant along the selected row. The term with \(t_{ij}\) has \(q\)-adic valuation at most \(-2e\) by the cofactor condition, and every term not using this cell is \(q\)-integral. The reduced determinant denominator is therefore divisible by \(q^{2e}\). Multiplying gives divisibility by \(\prod_{i,j} h_{ij}^2\) and the bound. Thus bounding rational determinant denominators by something of size \(M^{O(m)}\) cannot hold uniformly even for the actual finite cubic grids in this example. This does not address arguments that avoid taking such determinants or that exploit their arrangement across many full output values.
