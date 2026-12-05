# A parameter difference-set estimate for true cubic outputs

Let \(A\) have cardinality \(K\) on the positive, injective tail of a fixed integer cubic \(F(x)=x^3+\lambda x\), with integer roots of height at most \(M\). Let \(T\) be any set of integer parameters and let \(q:T\to F(A)\) be a bijection. Set \(L=|T-T|\), and write \(D=C_{\eta,F}M^\eta\), with an adjustable exponent. For a polynomial \(Q\in\mathbb Q[X]\) of degree \(d\ge3\) with common denominator at most \(M^C\) for fixed \(C\), if \(Q(t)=q(t)\) for all \(t\in T\), then the complete eighth moment satisfies
\[
                        E_8(F(A))\ll D\,d\,L K^4.                      \tag{1}
\]
The implied constant is uniform in \(d\) and in the numerators of \(Q\); for varying \(d\) a genuine common denominator bound is required. If \(Q\) is integral, no height assumptions on the parameters, degree, or coefficients are needed. For fixed \(d\) an arbitrary real polynomial with these values also suffices whenever the translated parameter set has polynomial diameter in \(M\). Interpolate from \(d+1\) distinct parameters after translating the origin, using the determinant of the integer Vandermonde matrix. If \(K\le d\) the ordinary sixth-power bound already implies (1), since \(L\ge K\). The roots need not form the image of a polynomial in the parameters; the hypothesis only specifies their output values there.

In particular this controls every selector \(A=R(T)\) of an injective polynomial trace on a small-difference integer parameter set by taking \(Q=F\circ R\). One may keep only one parameter per actual root in the noninjective case. The target follows up to an adjustable height loss when \(dL\le K M^{o(1)}\). A fixed power below sixth follows for polynomial heights when \(dL\le K^{2-\delta}\). Thus sparse polynomial inputs with almost-quadratic **raw** difference sets need not support near-sixth energy if their antecedents are additively compressed. The parameter dependence also controls unbounded integral degrees below the stated threshold.

## Proof and a more general test

For each pair \(h,k\ne0\) define the eligible bases by \(t,t+h,t+k,t+h+k\in T\); the two middle vertices can coincide. Write
\[
 d_q(t;h,k)=q(t+h+k)-q(t+h)-q(t+k)+q(t).
\]
For \(n\ne0\), let \(B(n)\) be the number of triples \((t,h,k)\) at these eligible bases with \(d_q=n\). More generally (1) follows with \(d\) replaced by \(1+\sup_{n\ne0} B(n)\), without any polynomial hypothesis. In the polynomial case the stronger \(B(n)\ll Dd\) follows immediately. For a common denominator \(b\), expansion in \(\mathbb Z[X,h,k]\) gives \(hk\mid bn\). For fixed \(n\ne0\), \(|bn|\ll M^{C+3}\) since the four outputs are actual cubic values. There are \(O(D)\) choices of the signed \(h,k\), by the divisor bound. For each choice \(d_Q(t;h,k)-n\) has degree exactly \(d-2\) with nonzero leading coefficient \(d(d-1)hk\,\operatorname{lc}(Q)\). Thus there are at most \(d-2\) bases.

For the moment calculation put \(f(\alpha)=\sum_{t\in T}e(\alpha q(t))\) and \(G_h(\alpha)=\sum_{t,t+h\in T}e(\alpha(q(t+h)-q(t)))\). Since \(|f|^2=K+\sum_{h\ne0}G_h\),
\[
        |f|^4\le 2K^2+2 L\sum_{h\ne0}|G_h|^2.
\]
The Fourier coefficients \(c(n)\) of \(|f|^4\) are nonnegative, \(c(0)=E_4(F(A))\ll DK^2\), and \(\sum_n c(n)=K^4\). For the fourth moment, \(F(x)+F(y)\) has divisor-bounded multiplicity at every positive value by the positive-tail binary factorization. Multiply the pointwise inequality by \(|f|^4\) and integrate. A zero-frequency term in \(\sum_{h\ne0}|G_h|^2\) is a genuine equality between two ordered pairs of outputs from a parameter rectangle, allowing \(k=0\); there are at most \(c(0)\) such terms, because the four ordered parameter vertices recover the rectangle and \(q\) is injective. The nonzero frequencies cost \(\sum_{n\ne0}B(n)c(-n)\). Therefore
\[
       E_8(F(A))\le 2K^2 c(0)+2L\biggl(c(0)^2+
                         \sum_{n\ne0}B(n)c(-n)\biggr).
\]
This proves the general estimate and (1). No convexity partition or nonvanishing assumption about second differences was needed.

A nonpolynomial arithmetic sufficient condition is that some \(1\le b\le M^C\) makes \(t-t'\mid b(q(t)-q(t'))\) for every distinct pair of parameters, and for each \(h,k,n\) with \(hkn\ne0\) there are at most \(J\) eligible bases giving \(d_q=n\). Then \(h\mid bn\) and \(k\mid bn\) separately suffice for \(B(n)\ll DJ\), so \(E_8\ll D(1+J)LK^4\). The congruence and the horizontal fibre bound are independent hypotheses.

These results exclude constructions carried by a supplied parameter of the indicated type. Every finite set admits an interpolating polynomial if its degree and denominators are unconstrained, so interpolation alone does not establish the required bounds for a general cubic support.
