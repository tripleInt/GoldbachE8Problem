# Fixed-degree curves in the first-moment and square-gap plane

This extends the line bound in square-gap-resultant-fibre.md to arbitrary affine algebraic curves of any fixed degree. It uses an exceptional quartic that the actual distinct-input cubic rows never meet. The bound is for a fixed cubic output total C, with the curve allowed to depend on the four fixed inputs of the original eight-slot row.

Use F(x)=x^3+lambda*x after the usual integral centering. Let a,b,c,d be the four signed evolving inputs, each from an integer set of size at most K and of height polynomially bounded in M. Assume their absolute values are distinct. Fix their cubic output sum C≠0. Write

    S=a+b+c+d,    Delta=a^2+b^2-c^2-d^2.

For each fixed positive integer d0, any nonzero polynomial G(S,Delta) of total degree at most d0 has at most C_(P,d0,eta) M^eta K such rows with G(S,Delta)=0. The coefficients of G can be real or complex and need no height bound. D below denotes this arbitrarily small height loss. The special case C=0 in the original eight-slot count is already at most D K^4 as a product of fourth moments.

## An exceptional quartic excluded by actual roots

Let N_a(S)=2(F(S-a)+F(a)-C), and put U_a=S^2-2aS+Delta. The four-slot identities in square-gap-resultant-fibre.md, with the signs of c,d reversed there, give

    U_a=2(b+c)(b+d),     N_a(S)=3(c+d) U_a.

For an actual row, U_a is nonzero since no two signed inputs have opposite values. Define

    H_C(S,Delta)=S^4+4lambda*S^2+3Delta^2-4CS.

Evaluating at Delta=2aS-S^2 gives the polynomial identity

    H_C(S,2aS-S^2)=2S N_a(S).

For general Delta the difference between the two evaluations of H_C is 3 U_a(Delta+2aS-S^2). Substituting the actual identity for N_a therefore yields

    H_C(S,Delta)=3 U_a U_b=12(a+c)(a+d)(b+c)(b+d).

It follows that every actual row under consideration avoids the zero set of H_C, including when S=0.

## Removing coefficient-height and common-component issues

Consider the set of actual moment pairs on the asserted degree-d0 curve. Their coordinates are bounded polynomially in M. Form the linear system given by evaluating all monomials of degree at most d0 at these pairs. Its number of columns is fixed. A nonzero complex solution implies that the system over the rationals has a nonzero kernel. Choosing a maximal independent minor and using cofactors produces a nonzero integer G of polynomial height and degree at most d0 vanishing on the same set. This step does not need a bound on the number of moment pairs.

Factor the new G over the rationals and delete every irreducible factor that also divides H_C, including all multiplicities. Every actual point still lies on the remaining polynomial G0 because H_C is nonzero there. Its coefficients can be chosen integral and of polynomial height. One elementary justification is to work with primitive integer factors and send S to T and Delta to T^(d0+1). Distinct monomials of a factor or the product remain distinct under this substitution. An integer factor of the resulting fixed-degree univariate integer polynomial has polynomially bounded coefficients, by the root bound, elementary symmetric functions, and divisibility of its leading coefficient. If G0 is a nonzero constant there are no points left. Otherwise G0 and H_C have no common component. Their common complex zeros form a set of bounded size. For example the nonzero resultant in Delta bounds the number of first coordinates, and H_C has fixed nonzero leading Delta coefficient and degree two.

## Fixing one input and factoring a resultant

For fixed a substitute Delta=2aS-S^2 into G0 and denote the resulting integer polynomial by g_a(S). For an actual point, U_a divides g_a(S) by the polynomial difference identity, and it divides N_a(S). If g_a and N_a have a common complex root S0, then S0 is nonzero because N_a(0)=-2C. The moment pair (S0,2aS0-S0^2) belongs to G0=H_C=0. Each of the boundedly many such pairs with S0 nonzero determines at most one a=(S0^2+Delta0)/(2S0). Thus only boundedly many a cause a common root. This also covers identically zero g_a, since a cubic N_a has a root over the complex numbers.

For each other a the resultant of g_a and N_a is a nonzero integer of polynomial height. The integral resultant identity makes U_a a signed divisor of it. Thus there are at most D values of U_a. For each value U, the actual S must solve

    G0(S,2aS-S^2+U)=0.

If this polynomial in S is identically zero for any U, the irreducible parabola Delta=2aS-S^2+U is a factor of G0. At most d0 different a have this property. Set those a aside as well. For every other a and each U, there are only a bounded number of choices for S. The identity N_a(S)=3(c+d)U specifies c+d, then b follows from S-a-(c+d). The value of Delta fixes c^2+d^2, so c,d are determined up to order. This counts D possibilities per normal a.

For the boundedly many exceptional a choose b freely. If the prescribed F(c)+F(d)=C-F(a)-F(b) is nonzero, its factorization as (c+d)(c^2-cd+d^2+lambda) gives D completions. The zero case occurs for at most three b, each with at most 3K pairs c,d. The cost for all exceptional a is therefore D K. Summing the normal case over up to K values of a proves the curve estimate.

## A global bound for an algebraic relation between both sides

Fix any partition of the eight signed slots into two groups of four and a two-versus-two separator for each group's squared gap. Let C be the signed F-sum of the first group, so the second sum is -C. Use (S,Delta) and (T,Gamma) for the two moment pairs. Let W(C,S,Delta,T,Gamma) be any nonzero polynomial in these five variables of fixed total degree, with arbitrary real or complex coefficients. The number of the original distinct-input rows that also satisfy W=0 is at most D K^5, uniformly in those coefficients.

First handle C=0 by the product of fourth moments. For any nonzero C, write W at that C as a polynomial in T,Gamma with coefficient polynomials in S,Delta. There are only boundedly many exceptional C at which all of these coefficients vanish as polynomials: choose one nonzero coefficient of W viewed in all four moment variables, which is a nonzero univariate polynomial in C. For each such C, either side has at most D K^2 quadruples, by choosing two slots and completing the last pair with prescribed nonzero F-sum on the distinct-absolute-value tail. Their product contributes D K^4 for boundedly many C.

For a remaining C choose one coefficient polynomial w_C(S,Delta) that is nonzero. For a first-group tuple with w_C nonzero, the allowed second-group moments lie on a nonzero degree-bounded curve, so there are D K second-group tuples by the fibre bound. First-group tuples with w_C=0 number at most D K by the same theorem, and for them one can leave the second-group moment pair unrestricted. If r_L(C) and r_R(-C) are the unrestricted four-slot counts for the two groups, the total at this C is bounded by D K(r_L(C)+r_R(-C)). Summing over C gives D K^5, because each of the two separate four-slot counts sums to at most K^4.

A high-count family therefore has full rank when evaluating the bounded-degree monomials in these five moment variables: any rank defect gives a nonzero polynomial vanishing on that family, and the preceding bound applies. This holds even for an equation with parameters chosen from the family. It counts the true exact eight-slot solutions, without assuming a distribution of model frequencies or requiring any transformed roots to stay in the support.

## Consequences and scope

For original eight-slot rows, the four anchor inputs have at most K^4 choices and specify C. A cover of the admissible moment pairs by L curves of degree at most d0, chosen separately for each anchor tuple, gives D L K^5. In particular each fixed-degree curve condition now contributes a fifth-power branch, including nonlinear relations between S and Delta. Conversely a branch with K^(6-tau) rows cannot be covered by fewer than D^(-1) K^(1-tau) such curves per anchor tuple after rebudgeting the height exponent. The proof does not supply a small-degree cover for arbitrary rows, and it does not control a large uncovered branch.
