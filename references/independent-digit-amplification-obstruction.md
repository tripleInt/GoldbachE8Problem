# Independent digit choices cannot amplify cubic collisions past the target

This is a restriction on counterexample constructions with independently combinable digit patterns. It concerns the ordinary integer cubic equality itself, so its upper bounds also apply after frozen filtering. There is no assumption on carries for the independent-choice result.

Fix a polynomial P with a nonzero cubic coefficient a, and real nonzero weights b_j. For each j let D_j be a finite alphabet of size m_j, and R_j a nonempty set in D_j^8 of allowed ordered digit columns. Set eps=(1,1,1,1,-1,-1,-1,-1). Suppose every choice v_j in R_j yields an exact equality

    sum_{l=1}^8 eps_l P(sum_j b_j v_{j,l})=0.                       (1)

Write L_j for the linear span of differences in R_j. At most three of the spaces L_j have dimension above four. If V=prod_j m_j and m=max_j m_j, the number of choices is therefore at most m^12 V^4. In the classical radix setting with injective digit expansion, V is the size of the full input support. Fixed alphabets, or alphabets of subpower size in V, give no counterexample by independent recombination, even with exact integer carries.

## Proof

Take differences independently in any three distinct column positions i,j,k in (1). The eight-term alternating sum cancels every monomial that uses fewer than all three of those positions. Cubic expansion and division by 6 a b_i b_j b_k yield

    sum_l eps_l u_l v_l w_l=0   for all u in L_i,v in L_j,w in L_k.  (2)

This first holds for actual pairwise differences and extends to their spans by trilinearity. Let S_k be the coordinate support of L_k and s_k its size. Some vector w in L_k is nonzero on all of S_k, since the real field is infinite and the union of the finitely many proper coordinate hyperplanes cannot cover L_k. Equation (2) then makes the projections of L_i and L_j to S_k orthogonal under a nondegenerate diagonal bilinear form on that coordinate space.

Suppose four L_j have dimension at least five, and work only with them. For every k the other two projections each have dimension at least 5-(8-s_k)=s_k-3. Orthogonality gives 2(s_k-3)<=s_k, hence s_k<=6. If s_k=6, every one of the other three spaces projects to dimension exactly three: pair it with either other projected space, whose dimension is at least three. Its dimension before projection is at least five, so its projection kernel is the entire two-dimensional coordinate complement of S_k. The other three spaces then all contain the same coordinate basis vector, contrary to their instance of (2).

It follows that all four supports have size five and each L_j is the entire coordinate space on its support. Each of the other three supports meets a fixed S_k in at least two coordinates, since its complement has size three. Each coordinate of S_k may belong to at most one of the other three supports, or the three spaces sharing it violate (2). The required six incidences exceed the five available coordinates. This contradiction proves the dimension cap.

A finite set in an affine d-plane in R^8 projects injectively to a suitable set of d coordinate positions, by choosing a full-rank d-by-d minor of a basis matrix. Therefore |R_j|<=m_j^dim(L_j). Multiply these bounds, paying at most m_j^4 extra for each of the at most three exceptional j. If three column positions use the exact same set R, the proof is shorter: choose w from its difference space L nonzero on its support S. Equation (2) makes L orthogonal to itself under the nondegenerate pairing on S, so 2 dim(L)<=|S|<=8.

## A stronger size bound with an injective integer digit expansion

Suppose the full digit support is injectively encoded by the weights, is contained in [1,M], and has cardinal K=V. Let J be the (at most three) exceptional columns and V_J=prod_{j in J} m_j. Fix the chosen columns outside J. Each of the eight inputs now lies in one of eight translates of the digit support for J. Their union is a subset of [1,M] of cardinal at most 8 V_J. Different choices of columns in J give distinct ordered integer rows by injectivity. The general sixth-power bound for ordinary cubic collision counts bounds the choices by C_{P,eta} M^eta V_J^6. The other columns contribute at most (K/V_J)^4. Thus the total is at most C_{P,eta} M^eta K^4 V_J^2. In particular a compact alphabet in each column or V_J<=sqrt(K) suffices to prevent an independent family with excess over the K^5 target. With bounded alphabet m, even a cover of K^(5+delta) rows by such independent all-valid rectangles would require at least K^(1+delta)/m^12 rectangles.

## Complementary compression when a radix is large enough to avoid carries

Independent choices of collision columns are not needed for this second argument. Suppose the integer support is any selector of digit polynomials U(T) of degree below d with digits in {0,...,m-1}, evaluated at the integer B. The degree-three polynomial discrepancy Q(T)=sum_l eps_l P(U_l(T)) has all coefficients bounded in absolute value by

    8 ( |a|d^2(m-1)^3 + |b|d(m-1)^2 + |c|(m-1) + |d0| ),

where P(X)=a X^3+b X^2+c X+d0. Call this bound C. In degree three there are at most d^2 input coefficient triples for each exponent. If B exceeds C and B>=m, Q(B)=0 forces Q=0: reduce modulo B to kill the constant coefficient, then divide by B and repeat. Consequently every collision survives evaluation instead at T=m. The latter evaluation is injective and all inputs lie in [0,m^d-1]. The weighted interval-height bound for the ordinary eighth moment gives at most C_{P,eta} (m^d)^(1+eta) K^4. Thus a selector of size K=m^(d-o(d)) has at most K^(5+o(1)+eta) rows after an arbitrarily small adjustment of eta. The estimate applies even to arbitrarily correlated rows in this no-carry and relatively dense digit setting. [Hughes–Wooley, Discrete restriction for (x,x^3) and related topics, Theorem 4.1(4.2)](https://www.math.purdue.edu/~twooley/publ/20210304kdv.pdf#page=10)

The evaluation argument also works with carries that have a small alphabet. Assume m>=2 and B>=m. Divide each Q with Q(B)=0 by the monic factor T-B, writing Q(T)=(T-B)R(T), with integer coefficients. If r_j and q_j are the coefficients of R and Q, then r_j=(r_(j-1)-q_j)/B starting from r_(-1)=0. The induction bound |r_j|<=C/(B-1) follows. There are at most 3(d-1) such coefficients, with the constant-polynomial case d=1 contributing only R=0. For each possible R, the compressed row has prescribed discrepancy (m-B)R(m). The shifted count is a Fourier coefficient of a nonnegative eighth power and is bounded by its zero coefficient. The resulting bound for all original rows is

    C_{P,eta} (m^d)^(1+eta) K^4 (1+2 floor(C/(B-1)))^(3(d-1)).

For example, with m tending to infinity and K=m^(d-o(d)), a fixed-size carry alphabet still gives a fifth-power bound up to arbitrarily small exponent loss. A carry alphabet of size at most m^(delta+o(1)) gives K^(5+3delta+o(1)+eta). Thus for a potential near-sixth-power support in this dense digit regime, the carry alphabet cannot be subpower in m or even below m^(1/3-c) for a fixed c>0 after taking eta small.

Correlated rows with large carry alphabets and sparse selectors of large digit boxes remain open. The two mechanisms give no arbitrary-support bound.
