# Genuine large-gap cubic rows with unmatched prime powers

The modular matching estimate requires a cross coincidence. The first two moment gaps can share a large prime power while all cross gaps remain units at that prime, even for genuine frozen rows. This example rules out inferring matching from those two divisibilities alone. It gives a single row for each height, not a counterexample to the theorem.

Use P(X)=X^3. Fix T=300 and split eight positive coordinates into signed pairs with plus offsets ±8, ±1 and minus offsets ±7, ±4, all added to T. Denote the resulting row by p, and write <...> for the signed sum over its eight slots. Since 8^2+1^2=7^2+4^2, its first three signed moments are zero.

All directions below are constant in each of the four displayed pairs. Set c_i=T^2+u_i^2 for u=(8,1,7,4), set A=c_1+c_3, and take the directions with pair values

    v0=(-15,-A,15,-A),       w=(0,c_3,c_2,0).

They satisfy <p^2 v0>=<p^2 w>=0. For the first identity use c_1-c_3=15 and c_4-c_2=15. Also <p v0^2>=0, <v0>=-60, <v0^3>=-4*15^3, and

    <p v0 w>=2T (-A c_3 -15 c_2) != 0.

Fix a prime ell>1000, take L=ell^n, R=1+L^2, and set v=R v0+L w. Let A2=<p v^2> and A3=<v^3>. Then |A2| is comparable to R L and |A3| to R^3, with constants independent of n. For large n they are nonzero. The tangent-line identity reads

    <(p+t v)^3> = t^2(3A2+t A3).

The second rational point is p+t v for t=-3A2/A3. Clear the one denominator using the positive scale |A3| to obtain the integer row

    x = |A3| p - 3 sign(A3) A2 v.

It has equal cube sums and its positive roots after normalization x/|A3| tend to p, since |t| max |v_i|=O(L/R). Its size M is comparable to R^3, and

    |Delta_1(x)| = 3 |A2 <v>| is comparable to R^2 L.

Thus its first-moment gap has order M^(5/6). The second moment need not match; the first already differs. Both Delta_1 and Delta_2 are divisible by L, because L divides A2 and both corresponding moments of p were zero. But A3 is a unit modulo ell, since A3 is congruent to <v0^3> modulo ell. The cross differences of p have absolute value at most 16 and are nonzero. Therefore all cross differences of x are units modulo ell. Equivalently the quartics differ by a nonzero constant modulo ell, even though their first three elementary symmetric functions agree there. None of the ell-power in gcd(Delta_1,Delta_2) is a modular-matching prime power.

The frozen exclusions hold for all sufficiently large n. At the base point p the only equal two-input sums across the two sides are the sums of the respective symmetric pairs, since the nonzero pair sums of plus offsets are ±7,±9, and of minus offsets are ±3,±11. For those symmetric pairs, the perturbed centers are different: the v0 values are different across the two signs except for the two entries -A, where the w values c_3 and 0 differ. Thus their input pair sums become distinct. Every cross pair of squared sums or cubed sums was already different at p. For different offset sums this follows by dominance of the T or T^2 term at T=300; for equal offset sum zero it follows because the offset magnitudes 8,1 and 7,4 are distinct. These inequalities persist because x/|A3| tends to p. The individual labels are distinct and positive, so cross individual cube coincidences are excluded as well.

For example, fixing epsilon=1/2 gives the strict large-gap threshold for all sufficiently large n. The support can be padded to size floor(M^(1/4)) to meet the corresponding large-support requirement without changing the row. The construction leaves entirely open the counting of many such rows in a common support.
