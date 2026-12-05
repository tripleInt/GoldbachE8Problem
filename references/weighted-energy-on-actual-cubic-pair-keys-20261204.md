# Robust energy bound on actual cubic pair keys with general nonnegative weights

Use \(M\le K^C\), \(S\), and \(K\) as in the [binary-sum growth result](logarithmic-growth-of-actual-cubic-binary-sums-20261204.md). A *pair key* here is an element of \(S+S\) or \(S-S\), with one sign choice used throughout. For any fixed \(A_0>0\), write
\[
 D_0=\exp(A_0\log K/\log\log(10K)).
\]
If \(w\) is a nonzero nonnegative function supported on the pair keys, let \(m=\sum w\), \(V=\sum w^2\). Under the single size hypothesis \(m^2/V\ge K^2/D_0\), there exists \(c=c(F,C,A_0)>0\) such that
\[
 E^+(w):=\sum_{x_1+x_2=x_3+x_4}\prod_{i=1}^4 w(x_i)
 \ll_{F,C,A_0} \frac{m^2 V}{(\log(2K))^c}.                              \tag{1}
\]
This also applies to actual representation weights after trimming, without any bound on the individual weights beyond the effective-size hypothesis. In particular it is robust against a small number of large coefficients.

First note that the binary-sum growth proof establishes the hereditary unweighted bound \(E^+(U)\ll |U|^3/(\log(2K))^{c_1}\) for every pair-key subset \(U\) satisfying \(|U|\ge K^2 \exp(-A_1\log K/\log\log(10K))\), with \(A_1\) any fixed constant. Its proof works for the minus sign as well: pin the first root in one actual signed representation per key and translate/refelect the box. BSG on \(U\) changes its size by a fixed power of the trial logarithmic loss, which can be absorbed in \(A_1+1\).

For (1), suppose \(E^+(w)\ge m^2 V/\ell\), \(\ell\ge1\). Fix a large absolute constant \(C_0\), and discard weights above \((2\ell)^{C_0}V/m\) or below \((2\ell)^{-C_0}V/m\). The upper tail has mass at most \((2\ell)^{-C_0}m\), and the lower tail has squared norm at most \((2\ell)^{-C_0}V\). Young's inequality, \(\|\widehat w\|_4^4\le (\sum w)^2\sum w^2\), and the triangle inequality in \(L^4\) show that the middle still has energy \(\gg m^2V/\ell\). Split this middle into \(O(1+\log \ell)\) dyadic levels. By another \(L^4\) triangle inequality, one level supported on \(U\) with weight of size \(R\) satisfies
\[
 R^4 E^+(U)\gg m^2 V/[\ell(1+\log \ell)^4].                           \tag{2}
\]
Since \(R\asymp_{\ell} V/m\) with factors bounded polynomially in \(2\ell\), and \(|U|\le m/R\), (2) gives
\[
 E^+(U)\gg |U|^3/(2\ell)^{C_1},\qquad
 |U|\gg (m^2/V)/(2\ell)^{C_1}
\]
for an absolute \(C_1\). For the second inequality also use \(E^+(U)\le |U|^3\) in (2). If \(\ell\le(\log(2K))^c\) for small fixed \(c\), the size lower bound qualifies for the hereditary unweighted result with \(A_1=A_0+1\). Taking \(c\) smaller than \(c_1/C_1\) gives a contradiction and proves (1).

For nonzero difference coefficients \(w\le r_{S-S}\) the classical divisor recovery gives \(V\le Dm\), with \(D\le\exp(O_{F,C}(\log K/\log\log(10K)))\). Thus (1) applies whenever the retained mass is at least \(K^2\exp(-A_2\log K/\log\log(10K))\) for fixed \(A_2\). For smaller mass and sufficiently large \(A_2\), \(E^+(w)\le Dm^3\) is already an absolute subexponential saving below \(K^6\). The diagonal weight at difference zero can always be kept outside a tail, as its contribution to standalone energy is only \(K^4\). In the general case (1) controls weighted energy relative to its own quadratic norm. A bound on the amount of mass at high representation multiplicity would be an additional input for an absolute bound on the original eighth moment.
