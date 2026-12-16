# The Thomson problem for twenty points

**A computer-assisted proof of global optimality and uniqueness**

For distinct unit vectors $`x_1,\ldots,x_{20}`$ in three dimensions, put

```math
E(X)=\sum_{1\le i<j\le20}\frac{1}{\|x_i-x_j\|}.
```

**Theorem.** The configuration in Section 2 minimizes $`E`$. Every global minimizer is obtained from it by an orthogonal transformation and a permutation of the points. Its full symmetry group is $`D_{3h}`$ of order twelve.

The minimum lies strictly between $`e_0`$ and $`e_0+10^{-100}`$, where the two lines below give consecutive digits.

```math
\begin{aligned}
 e_0={}&150.88156833375650338840139772019395309427967060738236\\
       &94265339459040518099651010769682492552224304702352.
\end{aligned}
```

The main distinction in the proof is between a graph defined by a fixed distance threshold and a triangulation of the convex hull. They need not have the same edges. Short missing diagonals are controlled geometrically, allowing the proof to work on whole triangulations without listing the possible contact graphs on each one.

The angular and energy bounds leave 33,493 triangulations to cover. Six survive the first comparisons. A local estimate proves uniqueness on the reference hull. Five other hulls are excluded by two subdivision trees and three inequalities on whole domains. The last two inequalities use a quadratic estimate across a shared edge, proved in Section 17.

The numerical search only supplies coefficients. The accompanying certificates check the signs, rounding losses and finite case coverage used below. Paths in the verification table are relative to the certificate directory.

### Geometry of the minimizer

The two poles lie on a threefold axis. Each of four horizontal planes at heights $`\pm A,\pm B`$ contains an equilateral triangle. The six remaining points lie on the equator. In each sector of angle $`2\pi/3`$ their longitude offsets are $`\pm\phi`$. The height parameters are approximately $`A=.693486`$ and $`B=.542222`$, with $`\cos\phi=.819237`$. Section 2 defines them by an isolated critical point. The triangles at the two positive heights differ in longitude by $`\pi/3`$. Reflection in the equator supplies the two lower triangles.

## 1. The comparison problem

Extend $`E`$ by $`+\infty`$ at collisions. This lower semicontinuous function attains its minimum on the compact product of spheres. The candidate of Section 2 shows that a minimizer $`Y`$ has distinct points and

```math
E(Y)\le U,\qquad U=150.881568334.
```

Write $`t_{ij}=y_i\cdot y_j`$ and $`f(t)=(2-2t)^{-1/2}`$. Since $`f'=f^3`$, the vanishing of the derivative in each tangent plane gives the equations

```math
\sum_{j\ne i} f'(t_{ij})(y_j-t_{ij}y_i)=0,\qquad 1\le i\le20.
```

All exclusions concern configurations subject to these necessary hypotheses. There is no symmetry assumption on $`Y`$. Decimal constants in inequalities are exact rationals. A stated decimal lower bound is rounded down.

### Two geometric graphs

The contact graph $`G`$ joins pairs with $`t_{ij}\ge 17/40`$. In Sections 4 and 5 we prove a separation bound and show that the short arcs form a connected planar drawing with only triangles and quadrilaterals as faces. From Section 7 onwards, $`T`$ denotes any triangulation of the boundary of the convex hull without new vertices. We prove that every three-cycle of $`T`$ is facial. Some edges of $`T`$ may fail to be contacts. A contact missing from $`T`$ crosses just one edge and has to be the other diagonal of two incident triangles.

### Conventions

Let $`g(X)`$ denote the list of the 190 off-diagonal entries of the Gram matrix, one per unordered pair. Its norm is Euclidean. Let $`P`$ denote the reference obtained by normalizing the rows of `local/reference.txt`. Labels in the data and in explicit lists begin at zero. Source rows in graph files begin at one. Algebraic symbols such as $`A,B`$ used for the candidate parameters are reused locally for points, classes or scalar bounds in later sections.

The main calculation uses three forms of positivity. Spherical harmonics give inequalities on pairs. Powers of tangent projections at a root give inequalities on triples. Supporting planes supply further inequalities on a face or across two faces. The last type can retain the interaction across an edge while using polynomials in only three variables at a time.

## 2. The extremal configuration

The poles have labels 4 and 13, with heights $`+1`$ and $`-1`$. In each row of the table, add $`2\pi j/3`$ to the indicated longitude for $`j=0,1,2`$ in label order. A point at height $`z`$ and longitude $`\theta`$ has coordinates $`(\sqrt{1-z^2}\cos\theta,\sqrt{1-z^2}\sin\theta,z)`$.

| Height | Initial longitude | Labels |
|---|---|---|
| $`A`$ | $`\pi/3`$ | 2, 10, 7 |
| $`-A`$ | $`\pi/3`$ | 19, 14, 5 |
| $`B`$ | 0 | 9, 11, 3 |
| $`-B`$ | 0 | 0, 18, 8 |
| 0 | $`\phi`$ | 15, 16, 12 |
| 0 | $`-\phi`$ | 6, 17, 1 |

Let $`C=\cos\phi`$ with $`0<\phi<\pi/2`$. Let $`F(A,B,C)`$ be the energy of the resulting configuration. Its gradient vanishes at exactly one point of

```math
[0.693,0.694]\times[0.542,0.543]\times[0.819,0.820].
```

This defines $`X`$. To 16 decimal places the parameters are

```math
(0.6934858852542113,\ 0.5422222757303874,\ 0.8192365638199402).
```

To prove this claim, differentiate each row in its one parameter using $`r(z)=\sqrt{1-z^2}`$, $`r'=-z/r`$, $`r''=-1/r^3`$. For a pair product $`s`$ and $`f=(2-2s)^{-1/2}`$ the Hessian contribution is

```math
3f^5 \nabla s\nabla s^T+f^3\nabla^2s.
```

The checker verifies $`\nabla^2F\succ I`$ throughout the box and $`\|\nabla F(m)\|<10^{-104}`$ at the triple of decimals called `seed` in the source. Its distance from the boundary exceeds $`10^{-4}`$. The lower bound

```math
F(y)\ge F(m)+\nabla F(m)\cdot(y-m)+\tfrac12\|y-m\|^2
```

puts the minimum in the interior. Strict convexity gives uniqueness. Integrating the Hessian along the segment from $`m`$ to the root shows that their distance is at most $`\|\nabla F(m)\|`$. Evaluating all products throughout this enclosure verifies the stated energy interval and

```math
|g(X)_{ij}-g(P)_{ij}|<10^{-101}\quad(i<j).
```

The group generated by a $`120^\circ`$ rotation, the vertical reflection $`\theta\mapsto-\theta`$ and the horizontal reflection $`z\mapsto-z`$ acts by permuting the labels. The spherical gradient transforms by the same orthogonal maps as the points. At a pole it vanishes by the rotation. At each off-equator vertex other than a pole, a vertical reflection fixes the point and forces the gradient along the meridian. At an equatorial vertex, horizontal reflection forces it along the equator. For each of the three six-point orbits the corresponding parameter derivative moves exactly those points, equivariantly and with nonzero speed in the indicated direction. Its contribution to the restricted gradient is six equal scalar products. Vanishing of all three derivatives therefore proves full stationarity.

### Graph and convex hull

Join pairs with product at least $`a`$ for any $`a\in[0.412,0.542]`$. The checker gives 51 edges of product above $`0.5422222755`$, 30 triangles and exactly two degree-six vertices, the poles. The other degrees are five. Three nonedges $`(0,9),(3,8),(11,18)`$ have products in $`(0.4119900073,0.4119900076)`$. All remaining products are below $`0.3423`$. Every product of distinct points is below $`0.694`$.

The full graph automorphism group has order 12. An automorphism fixing the two poles preserves the cycle
$`(9,2,11,10,3,7)`$ induced by the upper neighbors. Exactly the odd positions in zero-based order have their two equatorial neighbors adjacent. This leaves at most six cycle symmetries. Each equatorial vertex has a distinct set of upper neighbors, and each lower neighbor has a distinct set of equatorial neighbors. The cycle action thus determines the rest. Exchanging the poles contributes a factor at most two. The 12 geometric maps described above attain the bound. The configuration spans three dimensions, so an orthogonal map is determined by its permutation. This proves that the full symmetry group is $`D_{3h}`$. Acting on the pairs gives 26 orbits. The checker separates the representative products, giving exactly 26 distinct values.

Each edge and the three listed nonedges satisfy $`1+x_i\cdot x_j>2(0.694)`$. The functional with vector $`x_i+x_j`$ is therefore strictly larger at its two endpoints than at the other vertices. These 54 exposed edges reach the planar maximum. The convex hull is three-dimensional and has 36 triangular faces by Euler's formula.

The strict supporting faces of the reference are checked once more by interval arithmetic in `census/candidate.py`. The two encodings of the reference, by heights and by normalized integer rows, are used for different comparisons. The bound on their pair products above connects them.

## 3. Local uniqueness for arbitrary perturbations

Put $`d_*(Y)=\min_{Q\in O(3)}\|YQ-X\|_F`$. We prove

```math
\|g(Y)-g(P)\|_2\le .21
 \quad\Longrightarrow\quad E(Y)\ge E(X)+.002\,d_*(Y)^2.
```

This estimate applies with the labels fixed and places no restriction on the contact graph of $`Y`$. The matrix inequalities in this section use interval elimination with positive pivots.

### Alignment

For the local estimate align $`Y`$ by an orthogonal transformation minimizing its distance from $`X`$. Then $`S=X^TY`$ is symmetric positive semidefinite by singular value decomposition. Write

```math
d_i=y_i-x_i,\quad D_i=\|d_i\|^2,\quad D=\sum_i D_i=d_*(Y)^2,
 \quad R=X^TX,\quad T=S-R,\quad M=(Y-X)^T(Y-X).
```

Use $`d`$ for the stacked displacement in $`\mathbb R^{60}`$. Put $`\delta=\|g(Y)-g(X)\|`$. The checker gives $`R\succ\rho I`$, $`\rho=6.64`$. The radius 0.21 around $`g(P)`$ implies $`\delta<0.211`$. Expansion yields

```math
2\delta^2=\operatorname{tr}(2MR+2T^2+4MT+M^2)
 =\operatorname{tr}\left((M+4T/3)^2+2T^2/9+4MS/3+2MR/3\right).
```

Thus $`D\le 3\delta^2/\rho<\rho`$. A sharper completion of squares gives

```math
\delta^2=\operatorname{tr}\big(MR+(T+M)^2-M^2/2\big)\ge D(\rho-D/2).
```

The right hand side is increasing for $`D<\rho`$ and exceeds $`0.211^2`$ at $`D=r^2`$ with $`r=0.082`$. Hence $`\sqrt D<r`$. The remainder of the local comparison requires only this displacement bound.

### A supporting inequality for one pair

For a fixed pair put

```math
s=x_i\cdot x_j,\quad u=\sqrt{2-2s},\quad v=\|y_i-y_j\|,\quad
 L=x_i\cdot d_j+x_j\cdot d_i,\quad q=d_i\cdot d_j,\quad z=L/u^2,\quad w=q/u^2.
```

Then $`v^2/u^2=1-2(z+w)`$. We have $`u^2>0.61`$ and $`|z|\le\sqrt2\,r/u^2<1/5`$. Put $`h=1+z+z^2/3>0`$. Factoring $`(vh/u-1)^2(vh/u+2)`$ gives

```math
\frac uv\ge\frac{3h-(v/u)^2h^3}{2}
 =1+z+w+\tfrac32z^2+3zw+\tfrac52z^3+a(z)z^4+b(z)z^2w,
```

where

```math
a(z)=\frac{2z^3+17z^2+63z+126}{54},\qquad
 b(z)=\frac{z^4+9z^3+36z^2+81z+108}{27}.
```

The polynomial $`9a-b^2`$ is positive on this interval. All its nonconstant coefficients are negative and its value at $`1/5`$ is $`437716709/284765625>0`$. Completing the square bounds the last two terms below by $`-9w^2/4`$.

### Quadratic and cubic terms

Define $`(Ud)_i=x_i\cdot d_i`$, $`J=I-U^TU`$ and $`Wd=\sum_i x_i\times d_i`$. We have $`Ud=-D_\bullet/2`$ with $`D_\bullet=(D_i)_i`$, and $`Wd=0`$ by alignment. Define a symmetric matrix $`H`$ and a symmetric cubic tensor $`C`$ by

```math
\begin{aligned}
 d^THd &= \sum_{i<j}\left[u^{-3}\left(q-\tfrac{s}{2}(D_i+D_j)\right)+\tfrac32 u^{-5}L^2\right],\\
 C[d,d,d]&=\sum_{i<j}\left(3u^{-5}Lq+\tfrac52u^{-7}L^3\right)
      -D_\bullet^T U H Jd .
\end{aligned}
```

In this section $`C`$ denotes the tensor, independent of the earlier angle parameter. Stationarity gives $`\sum_{i<j}u^{-3}L=-\sum_{i<j}u^{-3}s(D_i+D_j)/2`$. Splitting $`d=Jd-U^TD_\bullet/2`$ produces the displayed cubic cross term and a radial term $`D_\bullet^TUHU^TD_\bullet/4`$.

The checker establishes

```math
UHU^T\succ-0.1 I,\qquad B=JHJ+18U^TU+10W^TW\succ 0.08 I.
```

For each vertex define the diagonal matrix $`K_i`$ with scalar blocks $`4.525 I_3`$ at $`i`$ and $`(9/8)u_{ij}^{-5}I_3`$ at all $`j\ne i`$. The checker proves $`K_i\prec 30B`$ for every $`i`$. Combining the radial term, the extra radial weight in $`B`$ and $`q^2\le D_iD_j`$ gives

```math
\begin{aligned}
 E(Y)-E(X)&\ge d^TBd+C[d,d,d]-\sum_i D_i\,d^TK_i d\\
 &\ge (1-30D)d^TBd+C[d,d,d].
\end{aligned}
```

In particular the fourth-order error is charged in the same quadratic form as the main term.

Write $`C_i`$ for the matrix slices of $`C`$, now indexed by scalar coordinates. Define

```math
A=0.62(I+1.6B)^{-1},\qquad
 F_i=C_i+2\sum_j A_{ij}C_j-A C_i-C_i A.
```

The $`F_i`$ are symmetric and $`\sum_i d_i\,d^TF_i d=C[d,d,d]`$, where here $`d_i`$ denotes a scalar coordinate. Indeed the three added contractions are $`2C[Ad,d,d]-C[d,Ad,d]-C[d,d,Ad]=0`$. This freedom to place the factors of the cubic term reduces the norm needed in the next test.

The final matrix check is

```math
S'_{ij}=\operatorname{tr}(B^{-1}F_i B^{-1}F_j),\qquad S'\prec 9.4^2 I.
```

Thus $`B^{-1/2}(\sum_i d_iF_i)B^{-1/2}`$ has squared Frobenius norm $`d^TS'd\le9.4^2 D`$. Bounding its operator norm by its Frobenius norm gives

```math
|C[d,d,d]|\le9.4\sqrt D\,d^TBd.
```

Consequently $`E(Y)-E(X)\ge (1-9.4r-30r^2)0.08D\ge0.002D`$ as claimed.

## 4. Separation and positive kernels

Use the stationary equations and $`E\le U`$ from Section 1. In this section lower bounds are obtained before the hull has been chosen. First we bound all products of distinct labels. Then we give the general comparison used for the contact and hull constraints.

### Pair separation

For the trial, use the integer square root of the product of squared row norms in the normalized dot product. Round this denominator down for nonnegative numerators and up otherwise. The result bounds $`t`$ above. The next integer above the square root of $`\lfloor10^{32}/(2-2t)\rfloor`$ bounds $`10^{16}f(t)`$ above, allowing equality. Summation gives $`E<150.881568333756513`$.

For every $`\ell`$, the Legendre matrix $`P_\ell(x_i\cdot x_j)`$ is a Gram matrix by the addition formula on the sphere. The first polynomial $`h=\sum h_\ell P_\ell`$ in `cert20.json` has $`h_\ell\ge0`$ for $`\ell>0`$. The check proves $`f\ge h`$ everywhere and $`f\ge h+g`$ for $`t\ge0.85`$. Such a pair would force $`E\ge190h_0-10\sum_{\ell>0}h_\ell+g>U`$.

Fix a pair $`X,Y`$ with product $`t`$, and set $`p=(1+t)/2,\ q=(1-t)/2`$. For any other label $`z`$ put $`a=X\cdot z,\ b=Y\cdot z`$. Its coordinates in the orthonormal frame along $`X+Y,X-Y`$ and their normal are $`u=(a+b)/(2\sqrt p),v=(a-b)/(2\sqrt q),w`$. The two tangent equations give

```math
(1+t)f(t)+\sum_z R_z=0,\qquad
 R_z=(b-ta)f(a)^3+(a-tb)f(b)^3 .
```

For the even orders $`m`$ in the file, the functions
$`B_{\ell m}=P_\ell^{(m)}(u)\operatorname{Re}[(v+iw)^m]`$
have the following convention. The derivative is the ordinary derivative and it multiplies the real part **of the power**. Their normalized versions are $`B_{\ell m}/\sqrt{n_{\ell m}}`$, with $`n_{\ell m}=(\ell+m)!/[(1+\mathbf1_{m>0})(\ell-m)!]`$. They are coordinates of the Legendre Gram vector. Put $`s_{\ell m}`$ equal to the stored shift times $`p^{\ell/2}q^{m/2}`$, $`L_z=\sum s_{\ell m}B_{\ell m}`$, and $`C=\sum n_{\ell m}s_{\ell m}^2/(2h_\ell)`$. Only $`h_\ell>0`$ is allowed in a denominator. Completing the harmonic squares on the 18 remaining labels yields

```math
\sum_{z<z'} f(z\cdot z')\ge153h_0-9\sum_{\ell>0}h_\ell +\sum_z L_z-C .
```

Consequently the average over the 18 choices of $`z`$ of

```math
(1+c(1+t))f(t)+153h_0-9\sum_{\ell>0}h_\ell-C-U+
 18\{f(a)+f(b)+L_z+cR_z\}
```

is at most $`E-U`$. Its strict positivity is impossible. The checker verifies positivity of the sum of two such expressions weighted by distance to the opposite band endpoint. For $`c\ge-1/2`$ it can replace $`f(t)`$ by its cubic Taylor lower bound at the left endpoint with constant factor rounded down. Clearing the positive cubed chords in $`a,b`$ gives a polynomial. All its Bernstein layers in $`t`$ are checked by integer subdivision in the other two chords. A box can be pruned when $`(a\pm b)^2\le2\pm2t`$ fails throughout. The bands successively lower the cap through $`0.82,0.8,0.785,0.779,0.778`$. Thus **every pair has product strictly below $`B=0.778`$**.

### Three-point comparisons

At root $`i`$ let $`z_{ij}`$ be the complex coordinate of the tangent projection of $`x_j`$ in an orthonormal frame. For real feature vectors $`\phi_{ij}`$ and $`G=FF^\top`$, subtract

```math
\left\|\sum_{j\ne i} F^\top\phi_{ij}\,z_{ij}^k\right\|^2
```

from the energy. Its diagonal terms are radial with factor $`(1-u^2)^k`$. The mixed terms use twice the bilinear form times $`Q_k=\operatorname{Re}[(\overline{z_{ij}}z_{il})^k]`$. With $`u=t_{ij}, v=t_{il}, w=t_{jl}`$, the recurrence starts at $`Q_0=1,Q_1=w-uv`$ and continues as

```math
Q_{k+1}=2Q_1Q_k-(1-u^2)(1-v^2)Q_{k-1}.
```

In addition, add or subtract any polynomial $`\lambda_{ij}(u)`$ times the root force dotted with $`x_j`$. Its mixed term is $`(w-uv)\lambda_{ij}(u)f'(v)`$, and its diagonal is $`\lambda_{ij}(u)(1+u)f(u)/2`$. A further nonnegative sum uses a Gram matrix on label classes, multiplying each Legendre matrix entrywise. Summing all entries gives a squared norm of a tensor sum. All polynomial bases denoted by $`T_j`$ in the code are Chebyshev bases.

Each comparison assigns the radial terms exactly once among triples. Its residual for each type must be at least the stored constant minus its verified loss. The checks convert radial terms and $`f'`$ to interval polynomials. One-variable inequalities after substituting chord length prove the directed error bounds. For $`f'`$, a uniform error costs at most that error times the sum of absolute coefficients of $`\lambda`$, since $`|w-uv|\le1`$. Each three-variable check uses the full box with Gram determinant $`D=1+2uvw-u^2-v^2-w^2\ge0`$.

The integer kernel floors tensor Bernstein coefficients of the residual and rounds those of $`D`$ up. A leaf succeeds if the lower polynomial plus a current allowance dominates a nonnegative rational multiple of the upper determinant coefficientwise. The positive scaling factors for the two polynomials can differ. This only changes the multiplier. Dyadic subdivision rounds the two arrays in opposite directions. At maximum depth the checker increases the common allowance until sufficient, ultimately allowing the negative of the least coefficient. Earlier accepted leaves remain valid. Swapping adjacent variables can restrict the checked region to sorted arguments only when both integer arrays have that exact symmetry. The split axes cycle, so 15 bits per coordinate cover depth 45. Input magnitudes are bounded by $`2^{61}`$, averages preserve this, the allowance is at most $`2^{61}`$, signed sums fit 64 bits and products fit 128 bits. The final loss is charged for all triples of the type.

## 5. The contact graph

Throughout this section $`B=.778`$ bounds every pair product. The graph has threshold $`a=.425`$ unless a different threshold is stated.

### Degrees

At a pole $`P`$, split the other 19 vertices into classes $`A,B'`$ of sizes $`d,19-d`$. To exclude at most three contacts at threshold $`0.425`$, choose $`d=3`$ and pad the neighborhood arbitrarily. Only the $`PB'`$ pairs require the extra upper bound $`0.425`$. For the two upper degree exclusions put $`d`$ chosen contacts in $`A`$, imposing only the corresponding lower bound on $`PA`$. All other pairs lie in $`[-1,B]`$.

The four tests $`PAA,PAB',PB'B'`$ and all-ordinary have multiplicities $`\binom d2,d(19-d),\binom{19-d}2,969`$. Root features append indicator-weighted Chebyshev coordinates for membership in $`A`$ at the pole, or for the endpoint being the pole elsewhere. Use four independent force weights on the two pole directions outwards, the direction to the pole and the ordinary-to-ordinary directions. For class matrices $`Z^\ell`$ the pair charge

```math
Z_{ij}(t)=\sum_\ell [Z^\ell_{ij}P_\ell(t)+(Z^\ell_{ii}+Z^\ell_{jj})/38]
```

includes both diagonal allocations. Summing over unordered pairs gives half the nonnegative full sum.

For pole pairs distribute radial terms and this charge over the 18 pole triples. For an endpoint in class $`i`$, the share correction has opposite signs and coefficients $`(19-d-\mathbf1_{i=B'})/18`$ and $`-(d-\mathbf1_{i=A})/18`$ according as the remaining endpoint is in $`A`$ or $`B'`$. They sum to zero. Distribute ordinary radial terms minus $`Z_{B'B'}+h`$ over 17 all-ordinary triples. Assign $`Z_{B'B'}+h-Z_{ij}`$ to the triple with the pole. These are precisely the four polynomial tests in `check_degree.py`.

| Excluded event | Certified strict lower bound |
|---|---:|
| Degree at most 3 at 0.425 | 150.881715906 |
| Degree at least 8 at 0.415 | 150.896031126 |
| Degree at least 7 at 0.465 | 150.884779173 |

By monotonicity, degrees at threshold $`a=0.425`$ lie in **4 through 7**. Every degree-seven vertex has at least one incident product below $`0.465`$. The degree tests include both endpoint assignments, a useful stronger formulation for the lower bound. Four incident products must be strictly greater than $`a`$.

### Crossing exclusion at 0.425

Call a pair a contact when its product is at least $`a=17/40`$. Suppose the minor arcs of two disjoint contact pairs cross, with diagonal products $`u,v`$ and side products $`s_i`$. Put $`p=(1+a)/2`$, $`r=(1+u)/2`$. At the intersection the combinations $`y,z`$ of each diagonal's endpoints with weights $`(1\pm A)/2,(1\pm D)/2`$ are positively proportional. Here $`A,D`$ are signed real parameters. Set $`X=A^2,Y=D^2`$. Then

```math
\|y\|^2=r+(1-r)X,\qquad
  \sqrt p\le\|y\|,\|z\|\le B/\sqrt p,
```

because $`y\cdot z=\|y\|\|z\|\le B`$. Thus $`u,v\le 2B^2/p-1\le0.700`$.

Use $`\tau=.267,\ h=\tau^2,\ c=.1388,\ \lambda=.850`$. The more heavily weighted endpoint of $`y`$ has product with the crossing unit vector at most $`B/\sqrt p`$, by comparison to $`z`$. Its squared product is

```math
1-\frac{r(1-r)(1-|A|)^2}{r+(1-r)A^2}.
```

This increases with $`r\ge p>1/2`$ and $`|A|`$. At $`p,\tau`$ it already exceeds $`B^2/p`$, so $`|A|,|D|<\tau`$. Put $`L=X+Y+XY`$. The inequality

```math
\sqrt{(p+(1-p)X)(p+(1-p)Y)}\ge p+cL
```

follows by squaring. The difference is
$`p(1-p)-2cp+[(1-p)^2-2cp]XY-c^2L^2`$.
Use $`XY\le h(X+Y)/2`$ and $`L^2\le2h(1+h/2)^2(X+Y)`$. The partial derivatives of $`4\|y\|\|z\|`$ in $`u,v`$ starting from $`a,a`$, holding $`X,Y`$ fixed, are at least $`(1-h)p/B\ge\lambda`$. For instance the first is $`(1-X)\|z\|/\|y\|`$.

The four weights in $`4y\cdot z`$ are $`(1\pm A)(1\pm D)`$. Subtracting one from each gives a vector with sum zero and squared norm $`4L`$. Cauchy–Schwarz and $`2rs\le r^2+s^2`$ now imply

```math
G=\sum_i\big(s_i-p+(s_i-p)^2/(4c)\big)-\lambda(u+v-2a)\ \ge0 .
```

Also $`s_i\ge S=.435`$. Otherwise $`y\cdot z<B-d(1-|A|)(1-|D|)`$ for $`d=(B-S)/4`$. But with $`w=|A|+|D|`$,

```math
d(1-|A|)(1-|D|)+c(X+Y)
 \ge d-dw+(2c+d)w^2/4\ge 2cd/(2c+d)\ge B-p .
```

The first inequality leaves $`(2c-d)(|A|-|D|)^2/4`$. This contradicts the preceding lower bound for $`\|y\|\|z\|`$. `verify.py` checks these rational comparisons.

The marked class now has four members, the ordinary class sixteen. Use pair types $`S,D,X,Y`$ for the four sides, two diagonals, 64 mixed pairs and 120 ordinary pairs. Their intervals are respectively $`[.435,B],[a,.700],[-1,B],[-1,B]`$. Use the three-point comparison with the additional subtraction $`\mu G`$, $`\mu\ge0`$. The marked and ordinary root kernels each use orders $`0,\ldots,10`$, with radial $`T_0,\ldots,T_{10-k}`$ in the product. Orders through 5 append features on sides and diagonals at marked roots and on mixed pairs at ordinary roots. At order zero these are the rescaled coordinates within the named interval and at positive orders the indicators of its pair type.

The types $`SSD,SXX,DXX,XXY,YYY`$ occur respectively $`4,64,32,480,560`$ times. Within each pair type, symmetry gives exactly $`n_T\#_T(p)/n_p`$ incident triples of type $`T`$ per pair $`p`$. Free share polynomials allocate parts of a pair's radial term to some incident types. The remaining type receives the balance divided by its own incidence. This accounts for every term once. The result is the sum of the five type constants minus losses, weighted by multiplicity, less the Legendre diagonal charge $`\sum_\ell(4Z^\ell_{11}+16Z^\ell_{22})`$. `C425.json` gives **$`E>150.882114702`$**, contradicting the ceiling. This check uses degree 28 tensors for the radial approximation, while degree and face comparisons use degree 24.

A normalized convex combination of a short triangle's vertices cannot equal another point. Its unnormalized norm is at least $`\sqrt{(1+2a)/3}>B`$, while the average product of its normalization with the vertices would equal that norm. The same holds for short edges, excluding interior labels and overlaps. Every short triangle therefore bounds an empty face. In particular every edge has at most two common neighbors.

### Count and connectivity

Let $`m`$ be the number of edges, $`T`$ the number of graph triangles and $`W=\sum_i\binom{d_i}2`$. Write

```math
H=T-2m+72,\qquad V=W-10m+300=n_4+n_7 .
```

The second identity uses the degree range. For a triple with $`j`$ contacts the comparison in `verify.py` adds
$`\alpha j/18+\beta\mathbf1_{j=3}+\gamma\binom j2+\delta/1140`$.
Every pair belongs to 18 triples, and every unordered wedge to one. With two separate radial bases for contacts and noncontacts and Legendre weights $`z_\ell`$, the resulting bound is

```math
E+\alpha m+\beta T+\gamma W+\delta
 \ge1140(C-\epsilon)-20\sum_\ell z_\ell.
```

At $`a=.425`$ the strong witness also subtracts nonnegative square weights times $`d_i+d_j-8,\ 14-d_i-d_j`$, or on contacts only $`2-c_{ij}`$, where $`c_{ij}`$ counts common contacts. These nonnegative factors follow from the preceding sections. For the degree sum count the incidences of the two remaining edges and add twice the pair's own contact indicator. For $`c_{ij}`$ count their simultaneous presence. The Legendre and root Gram factors as well as the affine parameters are read as dyadic rationals.

`check_face.py` charges $`160\cdot10^{-9}`$ per triple and any further loss from the verifier. After $`E\le U`$ the certified inequality gives $`H<0.991`$, so $`H\le0`$ by integrality. The separate 0.44 witness gives $`H\le1`$ at that threshold without degree or drawing assumptions. Deleting a contact changes $`H`$ by $`2-c_{ij}\ge0`$. Thus all intermediate thresholds give $`H\le1`$.

Count the $`c`$ connected components in their separate sphere embeddings. Facial walks have length at least three, and all 3-cycles are facial on exactly one side by the degree bound and emptiness. Euler's identity gives

```math
H=8(c-1)+\sum_{F:\,|F|\ge4}(|F|-4).
```

At $`a=.425`$ this forces $`c=1,H=0`$. There are exactly $`54-m`$ quadrilaterals and $`2m-72`$ triangular faces.

In particular every quadrilateral walk here is a simple cycle. A repeated vertex on a walk of length four would force backtracking, impossible at minimum degree four. These face counts will control the weak edges of a triangulation.

## 6. Common contacts

Assume stationarity, $`E\le150.881568334`$ and all products below $`.778`$. For threshold $`a`$ place an edge when $`t\ge a`$. The following **closed bands require at least one common neighbor**.

| $`a`$ | Band | Use |
|---|---|---|
| .425 | $`[.025,.56]`$ | Candidate graph and refined graph comparisons |
| .455 | $`[.19,.46]`$ | The hull comparison |

For the two bands starting at $`.10`$ and $`.19`$, `replay.py` invokes the exact marked pair proof, setting one of the two third-point products at most $`a`$. If no common contact exists, at least one is below $`a`$. The checked polynomial is symmetric in the two products. Each third point can therefore be considered in the same rectangle. The arithmetic uses this relaxation separately on each closed band.

### Extension to 1/40

The four endpoint files `w025.json` through `w100.json` extend the first band down to $`.025`$. They specialize the 18-point proof, sections 3–5 with $`N=20,M=18,C=1140,K=11`$, twelve positive Legendre orders, eleven force coefficients and Chebyshev argument $`(1000t+111)/889`$. The common-neighbor count is zero. Both the normal force multiplier and the charge multiplier vanish. The dyadic denominator is $`2^{52}`$. Each positive matrix is checked by rational elimination and $`C b_0>150.88156834`$ is tested for the endpoint constant $`b_0`$.

For clarity, the unmarked triple slack is the sum over its three pairs of their energy shares, less the Legendre, force and rooted contributions, less $`b_0+\tau`$. Energy and radial diagonal terms have multiplicity 18. The rooted kernel cross term at incident products $`u,v`$ and opposite product $`w`$ is twice the radial bilinear form times the real angular polynomial $`Q_k`$. At the two marked vertices complete the leading rooted form on $`S=\sum_j B_k(t_j)\zeta_j^k`$ using its extra columns. Positive semidefiniteness gives $`S^*GS\ge 2c^T\Re S+2e^T\Im S-H`$ with $`H`$ the trace of the extra block. Here $`B_k`$ holds Chebyshev terms through order $`11-k`$ and $`\zeta_j`$ is the complex tangent projection with the other marked endpoint as reference direction. Scale the extra columns and rows by $`(d\sqrt{1-t^2})^k`$, where $`d`$ is the lower rational approximation to $`(1-t_0^2)^{-1/2}`$ at the witness endpoint. This is a congruence. Distribute the trace cost, mutual endpoint contributions and $`C\tau`$ over the 18 marked triples. The additional opening force again sums to zero. The exact summation is the formula for $`L_*`$ in the linked section 4 with the above substitutions.

`polynomial.py` clears the three cubed chords. The chord substitution $`(1333+667x)/1000`$ on $`[-1,1]`$ covers $`[\sqrt{.444},2]`$. `verify.cpp` checks the symmetric polynomial on ordered chords using the Gram determinant, downward-rounded dyadic Taylor subdivision and a charged absolute error for each discarded or rounded coefficient. The exact coefficient norm is below $`2^{75}`$ initially. Each of at most 71 splits increases it by at most twice the number of generated pre-collection terms, bounded by $`2\cdot52^4`$ per split. Degree indices are below 52, so the intermediate binomial products fit signed 128-bit arithmetic.

On each of the three intervals between consecutive knots, `marked.py` uses the linear interpolation weights in $`t`$, common to the entire sum. Both endpoints already have nonnegative unmarked slack. The marked contribution is checked on the two other chords, with a degree-four enclosure in the marked chord and a uniform bound for its higher powers. `marked.cpp` covers both possible signs of the normal projection, including the coplanar case. The four endpoint and three interval obligations are linked by the checks on metadata, exact endpoints and shared files in `replay.py`.

## 7. A covering radius and the faces of the hull

We now pass to the convex hull. Write $`b=.778`$. The next two tests apply to every stationary configuration under the energy ceiling. The first is a statement about arbitrary directions, the second about three labels close to one vertex.

| Excluded event | Certified lower bound on $`E`$ | Subdivision nodes |
|---|---:|---:|
| A direction $`n`$ has $`n\cdot x_i\le0.798`$ for every $`i`$ | $`>150.882263156`$ | 54,626 |
| A point has three products each $`\ge0.69`$ and their mean is $`\ge0.749`$ | $`>150.887385405`$ | 10,136 |

The first event uses a twenty-first **uncharged** point to represent an arbitrary direction. The second event allows the remaining sixteen products to range over the full interval $`[-1,b]`$. Neither test requires a prior valence estimate.

### The one-pole comparison

The proof extends the one-pole calculation in Sections 1, 7 and 8 of the 18-point proof. Denote the pole by $`P`$ and the remaining classes by $`A,B`$. In the cap test $`P`$ is the auxiliary direction, $`|A|=0`$ and $`|B|=20`$. In the second test $`P`$ is a real label, $`|A|=3`$ and $`|B|=16`$. Write $`n=1+|A|+|B|`$. The four triple classes $`PAA,PAB,PBB,`$ and ordinary have counts

```math
\binom{|A|}2,\quad |A||B|,\quad \binom{|B|}2,\quad \binom{n-1}3 .
```

Zero-count classes require no check. The ordinary pair domain is $`[-1,b]`$. For the cap test pole products are in $`[-1,h]`$. For the second test they are in $`[0.69,b]`$ on $`A`$ and $`[-1,b]`$ on $`B`$.

At each root use complex coordinates $`\zeta`$ for tangent projections, and subtract nonnegative Hermitian forms of $`\sum_j \zeta_j^k\phi_k(t_j)`$ over the other labels. The basis at order $`k`$ comprises the first $`K+1-k`$ Chebyshev polynomials on $`g(t)=(2t+1-b)/(1+b)`$, optionally followed by copies of its first few entries multiplied by an indicator. This indicator marks $`A`$ at a pole root and marks $`P`$ at ordinary roots. The root choices and orders are encoded by the two lists of rational Gram factors. At a root with incident products $`u,v`$ and opposite product $`w`$, a cross term carries twice the real part

```math
Q_0=1,\quad Q_1=w-uv,\quad Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}.
```

A diagonal term carries $`(1-u^2)^k`$. All labels participate in these forms, including the auxiliary point.

Subtract the stationary tangent force at each real label dotted with a freely weighted sum of tangent projections. The multiplier polynomials in $`g`$ are named `r,o,w,s` for $`P\to A,P\to B`$, ordinary to pole, and ordinary to ordinary. A directed cross term is $`\lambda(u)(w-uv)(2-2v)^{-3/2}`$. Its diagonal counterpart is $`\lambda(u)(1+u)(2-2u)^{-1/2}/2`$. An auxiliary pole carries no energy and no force. Its direction is still allowed in the multiplier at an ordinary root. In that case the force leg must go to an ordinary label.

For each positive Legendre order use a class Gram matrix $`M^\ell`$ and subtract the pair terms

```math
Z_{ij}(t)=\sum_\ell\left(M^\ell_{ij}P_\ell(t)+
\frac{M^\ell_{ii}+M^\ell_{jj}}{2(n-1)}\right).
```

Their sum over unordered pairs is nonnegative by the addition formula, including the auxiliary point. The second test also subtracts $`\mu\sum_{i\in A}(t_{Pi}-0.750)`$, with $`\mu\ge0`$. At mean at least $`0.749`$ this costs at most $`3\mu/1000`$ in the final bound.

Distribute the energy and all diagonal terms of each pole pair over its $`n-2`$ incident triples and those of each ordinary pair over its $`n-3`$ ordinary triples. Distribute pole $`Z`$ likewise. For a pole pair to class $`i`$, the free polynomial `a` or `b` in the normalized pair coordinate receives multiplier $`-(|B|-1_{i=B})/(n-2)`$ when the other label is in $`A`$, and $`(|A|-1_{i=A})/(n-2)`$ otherwise. These corrections cancel. For an ordinary pair use $`-Z_{BB}-H`$ on the ordinary triples, shared evenly, and $`Z_{BB}-Z_{ij}+H`$ on its unique pole triple, with the free polynomial $`H`$ encoded by `h`. This yields exactly the four checked residuals.

The radial approximations are verified after clearing a chord or its cube by rational univariate Bernstein tests. The uniform error in the inverse cube is multiplied by a bound for the multiplier, since $`|w-uv|\le1`$. For real pair arguments this is the sum of absolute Chebyshev coefficients. For a dummy pole product, $`g(h)>1`$, so coefficient $`j`$ is additionally multiplied by $`T_j(g(h))`$, bounding its basis function throughout the larger interval. Each remaining polynomial is checked on its entire box intersected with $`1+2uvw-u^2-v^2-w^2\ge0`$ by the degree-24 integer Bernstein routine. The checker subtracts any loss times the full multiplicity. Both certificates replay with zero subdivision loss.

### Why every three-cycle is facial

Write $`h=0.798`$. By the first exclusion, the support function of the convex hull exceeds $`h`$ everywhere, so the hull contains the ball of radius $`h`$ about the origin. Every label is exposed by its own direction. Radial projection of any triangulation as above gives a simple sphere triangulation with shorter great-circle arcs. Every edge $`XY`$ has a unit supporting normal $`n`$ with $`n\cdot X=n\cdot Y=s>h`$. Thus

```math
X\cdot Y=2\left\|\frac{X+Y}{2}\right\|^2-1\ge2s^2-1>2h^2-1=0.273608.
```

Consider a three-cycle with vertices $`A_i`$. These three points have pairwise positive products and span a small spherical triangle. Collinearity on a great circle would put one of them inside an edge. If a distinct label $`z`$ is strictly inside, it is the normalization of a positive combination of the $`A_i`$. Hence $`p_i=z\cdot A_i>0`$, and the three projected directions at $`z`$ surround the origin. Their three angular gaps lie in $`(0,\pi)`$ and sum to $`2\pi`$.

For a side $`A_iA_j`$ take its supporting normal and write $`r=n\cdot z\le s`$. The angle at $`z`$ from $`A_i`$ to $`n`$ has cosine

```math
\frac{s-rp_i}{\sqrt{(1-r^2)(1-p_i^2)}}\ \ge\ c(p_i),\qquad
c(p)=\begin{cases}
\sqrt{(h^2-p^2)/(1-p^2)},&p\le h^2,\\
\displaystyle\frac{h}{\sqrt{1-h^2}}\sqrt{\frac{1-p}{1+p}},&p\ge h^2 .
\end{cases}
```

Indeed $`n\ne\pm z`$ because $`s>b\ge p_i>0`$. At fixed $`r`$ take $`s=\max(h,r)`$ for the lower bound. On $`r\le h`$ the derivative in $`r`$ has sign $`hr-p_i`$ and on $`r\ge h`$ the function is increasing. This gives the two displayed cases.

Put $`\alpha_i=\arccos c(p_i)`$. Each gap is at most $`\alpha_i+\alpha_j`$, so $`\sum_i\alpha_i\ge\pi`$. Since $`c`$ decreases, each $`\alpha_i\ge\pi-2\arccos c(b)`$. Consequently

```math
c(p_i)\le1-2c(b)^2<c(0.69),\qquad p_i>0.69.
```

By concavity of cosine on $`[0,\pi/2]`$, the mean of the three $`c(p_i)`$ is at most $`1/2`$. On $`[0.69,b]`$, the second derivative of $`c`$ is $`c(p)(1-2p)/(1-p^2)^2<0`$. A decreasing affine lower bound is the secant joining its endpoint values rounded down to ten decimal places. This line is still above $`1/2`$ at $`p=0.749`$, as checked by exact integer square roots. The mean of the $`p_i`$ must therefore exceed $`0.749`$, contradicting the second exclusion.

Thus no three-cycle encloses a vertex on its small side. In a simple triangulation that side is a single face. Euler's formula gives the stated counts, and each vertex has degree at least four, since the link triangle of a degree-three vertex would separate it from the other sixteen vertices.

## 8. Missing contacts and weak edges

Let $`U_1 V`$ be absent from the triangulated hull with $`t=U_1\cdot V\ge0.425`$. Put $`p=(1+t)/2\ge p_0=0.7125`$. Its short arc cannot contain another vertex, since the norm of every convex combination of $`U_1,V`$ is at least $`\sqrt p>b`$ and the scalar products of any other label with these endpoints are at most $`b`$. There are no overlaps with edges, by the same argument for hull edges using $`h>b`$. Hence the arc crosses at least one edge in its interior, since otherwise it is contained in the closure of a single triangular face.

Take **any** crossed edge $`XY`$. At the intersection the two chord segments give points

```math
y=\frac{(1+A)U_1+(1-A)V}{2},\qquad z=\frac{(1-B)X+(1+B)Y}{2}=ky,\qquad |A|,|B|<1 .
```

Here $`k\ge1`$ because $`y`$ is in the convex hull and $`z`$ is on its boundary on the same ray from the origin. Write $`s=|A|`$, $`r=p+(1-p)s^2=\|y\|^2`$, and $`q=(1+X\cdot Y)/2`$. The greater of $`U_1\cdot z,V\cdot z`$ is $`k(p+(1-p)s)\le b`$. In particular $`p\le b`$, giving the nonedge cap $`2b-1=0.556`$. Put

```math
d=\frac{b-p}{1-p},\qquad D=\frac{b-p}{1-b},\qquad
s\le d\le d_0=\frac{b-p_0}{1-p_0}<\frac13 .
```

The endpoint of greater weight in $`z`$ gives

```math
k^2r=\|z\|^2=q+(1-q)B^2,\qquad
 \frac{\|z\|^2+|B|}{1+|B|}\le kb .
```

Since $`k\le1/\sqrt p<1/b`$, these imply

```math
|B|\le \frac{kb-k^2r}{1-kb}\le\frac{b-r}{1-b}=\frac{d-s^2}{1-d}\le D,\qquad
 X\cdot Y\ge2\frac{p-D^2}{1-D^2}-1 .
```

The first fraction decreases in $`k`$ because its derivative has numerator $`b-2kr+k^2br`$, negative at $`k=1`$ and decreasing up to $`1/b`$. The last bound increases with $`p`$ because $`D`$ decreases.

| Absent product at least | Forced crossing hull product exceeds |
|---:|---:|
| 0.425 | 0.370 |
| 0.440 | 0.398 |
| 0.455 | 0.425 |
| 0.465 | 0.440 |

In particular a nonedge of $`T`$ has product below $`.455`$. Otherwise there would be two crossing contact arcs, contrary to Section 5.

### Why there cannot be a second crossing

Use the orthonormal directions of $`U_1+V,U_1-V`$ and their normal. Write the coordinates of $`X`$ as $`(\alpha,\beta,\gamma)`$, and

```math
\mu=\sqrt p\,\alpha,\qquad \nu=\sqrt{1-p}\,\beta,\qquad \mu+|\nu|\le b.
```

The endpoint of $`U_1 V`$ with lesser product with $`X`$ has product at least $`k(p-(1-p)s)`$ with $`z`$, and at most $`b`$ with $`Y`$. By taking its product with the convex combination defining $`z`$,

```math
|\nu|\le \frac{b-k(p-(1-p)s)}{1-B}
 \le (1-p)\frac{(d+s)(1-d)}{1-2d+s^2}
 \le 2(1-p)D .
```

For the first inequality use $`\mu-|\nu|\le b-2|\nu|`$. The fraction involving $`s`$ is increasing for $`0\le s\le d`$ since $`1-2d-2ds-s^2\ge1-2d-3d^2>0`$. Also

```math
\mu+A\nu=X\cdot y=\frac{kr-B/k}{1-B}\ge\frac{p-D}{1-D}.
```

Indeed the middle fraction decreases in $`B`$ as $`k^2r\le1`$. With $`D_0=(b-p_0)/(1-b)`$ this yields

```math
\mu\ge \frac{p_0-D_0}{1-D_0}-2d_0(1-p_0)D_0 .
```

The same estimates apply to $`Y`$ by swapping the two labels. Since $`p_0\le p\le b`$, every endpoint of **every** crossed edge projects to the pentagon

```math
0.625\le\alpha\le0.923-0.558|\beta|,\qquad |\beta|\le0.317 .
```

For the sloping bound it suffices to use $`\sqrt{p_0}\alpha+\sqrt{1-b}\,|\beta|\le b`$. The five vertices are strictly inside the unit disk. For two projections in this pentagon, the scalar product of their same-side lifts is

```math
xx'+yy'+\sqrt{1-x^2-y^2}\sqrt{1-x'^2-y'^2}.
```

This function is concave in each projection separately. Its minimum is attained at a pair of vertices of the pentagon. The 25 exact comparisons in `geometry.py` all give a value strictly above $`b`$.

The endpoints of a crossed edge have opposite signs of $`\gamma`$. The pair bound therefore permits at most one label on each side among all crossing endpoints. This proves uniqueness of the crossing. In particular $`U_1XY`$ and $`VXY`$ are the two faces at $`XY`$. **A hull nonedge that is not the opposite diagonal of two incident triangular faces has product below $`0.425`$.** The same conclusion holds if the only available shared edges have product at most $`0.370`$.

### A matching in the dual map

Call an edge of $`T`$ weak if its product is less than $`.425`$. We claim that no triangular face contains two weak edges. A missing contact can be inserted by flipping the one edge that it crosses.

To prove this, every edge of $`G`$ absent from $`T`$ crosses exactly one edge $`XY`$ of $`T`$, and is its opposite diagonal $`UV`$ by the projection argument. Because contacts cannot cross, $`XY`$ is weak. Moreover **all four sides are contacts**. In the notation of that argument,

```math
p=(1+U\cdot V)/2,\quad s=|A|,\quad
 d=(b-p)/(1-p),\quad D=(b-p)/(1-b),
```

and $`z=((1-B)X+(1+B)Y)/2=k y`$, where $`y`$ is a convex combination of $`U,V`$, $`k\ge1`$, $`0\le s\le d`$ and $`|B|\le(d-s^2)/(1-d)`$. For either $`W=U,V`$,

```math
W\cdot X\ge b-2\frac{b-k(p-(1-p)s)}{1-B}
 \ge b-2(1-p)\frac{(d+s)(1-d)}{1-2d+s^2}
 \ge b-4(1-p)D>.438.
```

The middle fraction is largest at $`s=d`$ since $`1-2d-3d^2>0`$. The last bound is weakest at $`p=.7125`$. The same argument applies to $`Y`$. See `geometry.py` for exact arithmetic.

Consequently no other weak edge shares either incident triangle with a flipped edge. The flips of $`T`$ can all be made in disjoint face interiors. The result is a triangulation containing $`G`$. Any other weak edge is an added diagonal inside a face of $`G`$. All those faces are quadrilaterals by the outer proof, with exactly one such diagonal each. In particular two unflipped weak edges cannot share a face of that triangulation, or of $`T`$. This proves the matching claim. If a pair is opposite several edges, a true missing contact still crosses just one. In this situation the verification allows all possible choices.

## 9. Valence of the triangulated hull

Use the hull theorem, the threshold graph bounds, stationarity and the common ceiling $`U=150.881568334`$. In particular, $`b=.778`$, $`h=.798`$ and every edge of any triangulation of the hull has product greater than $`2h^2-1=.273608`$. Every missing edge has product below $`.455`$, since otherwise a contact arc would cross an edge of product greater than $`.425`$.

The two exclusions below prove that $`T`$ has maximum degree seven.

| Event at pole $`P`$ | Number $`d`$ selected | Energy lower bound, rounded down |
|---|---:|---:|
| At least nine hull neighbors | 9 | 150.894565800 |
| Exactly eight hull neighbors | 8 | 150.882234118 |

### Why the cyclic order suffices

The link of a hull vertex is an induced cycle because every 3-cycle is facial. If there are nine or more neighbors, choose any nine containing every label with product at least $`.465`$ with the pole. These labels are all neighbors and number at most six by the separate valence bound at $`.465`$. If there are exactly eight, choose all eight. Call the selected set $`A`$, and the other $`19-d`$ labels $`B`$. The upper bound on a pole-to-$`B`$ product is $`q=.465`$ in the first case and $`.455`$ in the second.

Use the cyclic order of the selected neighbors about the pole. Two labels nonconsecutive in this order are nonconsecutive in the original link, hence are a hull nonedge. Their product is below $`q`$. There are exactly $`d`$ consecutive unordered pairs. If $`u,v`$ are their products with $`P`$ and $`w`$ their mutual product, their smaller tangent angle is

```math
\theta=\arccos\frac{w-uv}{\sqrt{(1-u^2)(1-v^2)}}.
```

The sum of these $`d`$ angles is at most $`2\pi`$. This holds even when the selection skips some neighbors and one positive cyclic gap exceeds $`\pi`$. The angular test only uses the inequality in this direction.

For exactly eight neighbors each consecutive pair and the pole form a supporting triangle. Its Gram determinant $`D=1+2uvw-u^2-v^2-w^2`$ satisfies

```math
R=D-\frac{2h^2}{1-h^2}(1-u)(1-v)(1-w)\ge0 .
```

Indeed, if its plane has distance $`s>h`$ from the origin, the Euclidean circumradius is $`\sqrt{1-s^2}`$. The determinant is $`s^2`$ times the squared norm of the cross product of two side vectors. Substitution of the triangle area $`abc/(4\sqrt{1-s^2})`$ for chord lengths $`a,b,c`$ proves equality with $`h`$ replaced by $`s`$. This argument includes a diagonal in a polygonal hull face. We do not use $`R`$ for the selection of nine.

### The angle terms in the energy inequality

Use the real pole, two ordinary classes, Legendre terms, rooted forms, force identities and polynomial sharing of the one-pole argument. The pole-to-$`A`$ interval is $`[.2736,.778]`$, pole-to-$`B`$ is $`[-1,q]`$ and other pairs start in $`[-1,.778]`$. The three classes $`PAB,PBB`$ and all-ordinary are unchanged. Split $`PAA`$ into two tests by the flag $`e`$ for consecutive labels. For $`e=0`$ replace the interval of $`w`$ by $`[-1,q]`$. Put $`m=\binom d2`$ and add to each $`PAA`$ slack

```math
\gamma(e-d/m)+\mu(e\theta-6.2832/m)- e W R.
```

The first term sums to zero. The other sums are nonpositive since $`\mu\ge0`$ and $`2\pi<6.2832`$. The nine-neighbor test has $`W=0`$. In the eight-neighbor test $`W`$ is a nonnegative linear combination of

```math
1,\quad z^2,\quad z^4,\quad z^8,\quad ((1.556-u-v)/1.01)^4,
 \qquad z=2(u-v).
```

All coefficients come from the witness, divided by its dyadic scale. The displayed additions leave a lower bound for $`E`$. Each region has its own loss, multiplied by its actual number of occurrences. The eight-neighbor check charges an additional small rational allowance before subdivision to shorten the run.

### Certifying the angle without transcendental interval branching

`angle.py` constructs a polynomial upper enclosure $`C`$ of the cosine. For $`t\in[.2736,.778]`$ use $`y=(50t^2-17)/33`$ with $`|y|<.403`$. Expand $`(1-t^2)^{-1/2}`$ as $`\sqrt{50/33}\sum_{k\ge0}\binom{2k}{k}(y/4)^k`$ through $`k=11`$. An integer square root rounds the prefactor down, and a geometric tail with first omitted coefficient bounds the absolute error $`\epsilon`$. Each true reciprocal root is at most 2. Thus for the truncated polynomial $`L`$ one may take

```math
C=(w-uv)L(u)L(v)+2(4+\epsilon)\epsilon.
```

The useful concave function on $`(-\infty,1]`$ agrees with $`\arccos c`$ on $`[0,1]`$ and with $`\pi/2-c`$ on $`c\le0`$. It is decreasing and lies below $`\arccos`$ on $`[-1,1]`$. On a box where all upper Bernstein coefficients $`c_j`$ of $`C`$ are at most one, the true angle is therefore at least the Bernstein-weighted mean of the function at $`c_j`$, by Jensen's inequality. No angle credit is taken if some coefficient exceeds one.

`angle.cpp` computes lower values in units of $`10^{-4}`$ radian. For $`c>0`$ the binary search uses a downward-rounded cosine table at $`j/10000`$, $`0\le j\le15707`$, from the degree-18 Taylor lower polynomial. For $`c\le0`$ it uses $`1.5707+\min(2,-c)`$ with downward rounding. The elementary constants used here follow, for instance, from $`3.14159<\pi<3.14160`$.

At each dyadic split the polynomial slack is rounded down, the determinant and cosine up. For the adjusted lower coefficients $`p_j`$ and upper determinant coefficients $`d_j`$, finding $`u/v\ge0`$ with $`p_j\ge(u/v)d_j`$ suffices throughout the feasible part. A final residual shift is explicitly deducted. Input tensors are bounded by $`2^{60}`$, and the scaled angle multiplier by $`2^{54}`$. De Casteljau sums, angle contributions and accumulated losses fit signed 64 bits. Products and ratio comparisons use signed 128 bits. The proof uses no floating-point evaluation of an angle.

## 10. A degree inequality from signed face contributions

Let $`n_d`$ be the number of vertices of degree $`d`$ in $`T`$. Our goal is

```math
V=n_4+n_7\le 5.
```

Neither Euler's relation nor the valence bound alone suffices. To charge the two incident triangles together we use a signed quantity on each side of an edge.

Use the outer, covering and hull degree theorems. Put $`u_{ij}=x_i\cdot x_j`$, $`f(t)=(2-2t)^{-1/2}`$. The configuration is stationary and has unordered energy $`E\le U=150.881568334`$. A polygonal hull face may be triangulated in any way without adding vertices. In the resulting simple triangulation all 3-cycles are facial, all degrees are 4 through 7, and all supporting faces have plane distance greater than $`h=.798`$. Use $`a=.2736,\ b=.778,\ q=.455`$. Hull edges have products in $`[a,b]`$, other pairs in $`[-1,q]`$. These intervals overlap. Their use is determined by the hull.

### The paired-face inequality

Let $`AB`$ be an edge with triangles $`ABC,ABD`$. Write $`t=A\cdot B,\ x=A\cdot C,\ y=B\cdot C`$ and

```math
D=1+2txy-t^2-x^2-y^2,\qquad
  \chi_C=(1+t-x-y) f(x) f(y).
```

Use the analogous notation for the other triangle. The two orientations across the edge are opposite by the sphere triangulation. Choose the sign of the cross product so that $`(A\times B)\cdot C=\sqrt{D_C}>0`$. Both determinants are positive since the face planes miss the origin. A supporting normal of the first triangle, scaled to have product one with each vertex, is

```math
n=\frac{A+B+\eta_C(A\times B)}{1+t},
 \qquad \eta_C=\frac{1+t-x-y}{\sqrt{D_C}}.
```

Then $`n\cdot D\le1`$ gives $`\eta_C+\eta_D\ge0`$, including equality for a diagonal of a flat polygonal face. The identity

```math
D_C+(1+t-x-y)^2=2(1+t)(1-x)(1-y)
```

shows that $`\chi_C=\sqrt{(1+t)/2}\,\eta_C/\sqrt{1+\eta_C^2}`$. The map in $`\eta_C`$ is odd and increasing. Hence

```math
\chi_C+\chi_D\ge0,\qquad
  F(\chi_C)+F(\chi_D)\ge0,\qquad
  F(z)=z-z^3+\tfrac35z^5-\tfrac17z^7.
```

Indeed $`|\chi|\le1`$ and $`F'(z)=(1-z^2)^3\ge0`$ on this interval. Both inequalities can be multiplied by arbitrary nonnegative functions of the common edge product.

There is also a one-face inequality

```math
R=D-\frac{2h^2}{1-h^2}(1-t)(1-x)(1-y)\ge0 .
```

The three-vertex Gram matrix minus $`h^2\mathbf1\mathbf1^\top`$ is positive semidefinite by projecting off the common unit supporting normal and using the plane distance. Its determinant is $`(1-h^2)R`$.

### Nonnegative quantities retained in the comparison

All coefficients here are the integers in `V16.json` divided by $`2^{49}`$. With $`z=(b-t)/(b-a)`$, read the 36 entries of `delaunay` in successive blocks of 12 as power polynomials $`P_0,P_1,P_2`$, constant term first. Set $`W=P_1+(1-z)P_2`$. The edge term is

```math
L_e=P_0(z)(\chi_C+\chi_D)+W(z)\big[F(\chi_C)+F(\chi_D)\big].
```

The five entries of `face` weight

```math
1,\quad \sum_i p_i^2,\quad \sum_i p_i^4,\quad
 \sum_{i<j}(p_i-p_j)^4,\quad
 ((3b-t-x-y)/1.52)^4,\qquad
 (p_1,p_2,p_3)=2(t-.53,x-.53,y-.53).
```

Call the resulting polynomial $`J`$. The total

```math
\mathcal L=\sum_e L_e+\sum_{\text{faces}} JR
```

is nonnegative. It is subtracted from the energy during the comparison. The checker verifies the signs of the coefficients, charges each $`JR`$ once, and charges each side of an edge term to its own triangle.

### Counting by the energy inequality

There are 54 edges, 36 triangles and $`W_2=\sum_i\binom{d_i}{2}=240+V`$ wedges. Thus the four numbers of label triples with $`j=0,1,2,3`$ hull edges are $`372+V,600-2V,132+V,36`$. This follows by counting edges and wedges inside all triples.

`verify_hull.py` uses the one-class identity of the contact count argument, with the two radial feature ranges now assigned by hull membership. At any root let $`\zeta`$ be the complex coordinate of a tangent projection in an orthonormal tangent frame. Subtract the squares of the sums of $`F_k^\top\phi_k(u)\zeta^k`$ over other labels. The Gram factors $`F_k`$ are stored in `roots`. Each feature uses Chebyshev polynomials on the linearly rescaled radial interval, with the other interval's slots zero. With products $`u,v`$ at the root and opposite product $`w`$, the real mixed powers start at $`Q_0=1,Q_1=w-uv`$ and obey $`Q_{k+1}=2Q_1Q_k-(1-u^2)(1-v^2)Q_{k-1}`$. The diagonal uses $`(1-u^2)^k`$. Also subtract the nonnegative Legendre sums with squared `zonal` coefficients. Add the tangent force identities with `st` weights, using $`f'=f^3`$. A directed mixed force term is $`(w-uv)\lambda(u)f'(v)`$. Its diagonal is $`(1+u)\lambda(u)f(u)/2`$. Each radial term is spread over 18 incident triples.

For a triple with $`j`$ hull edges add

```math
\alpha j/18 +\beta\,\mathbf1_{j=3}+\gamma\binom j2+\delta/1140,
```

using `linear`. Two further coefficients multiply $`j/18-54/1140`$ and $`\mathbf1_{j=3}-36/1140`$, both summing to zero. The polynomial `spokes` on each hull edge multiplies $`2/18-\mathbf1_{j=3}`$ and sums to zero over that edge's triples. This last cancellation uses **exactly two** incident graph triangles. Degree factors subtract nonnegative squares times $`d_i+d_j-8`$, $`14-d_i-d_j`$ or, on hull edges, $`2-c_{ij}`$, where $`c_{ij}`$ counts common neighbors. For these identities, count the other two edges of each triple individually or simultaneously and account for the original edge twice in the degree sum.

For each type the residual after all these operations is at least the `constant` minus the verified loss. The checker charges $`380\cdot10^{-9}`$ per triple before subdivision. There was zero additional loss on all four boxes. With $`Z_\ell`$ the squared zonal coefficients, this yields

```math
E+54\alpha+36\beta+(240+V)\gamma+\delta
 \ \ge\ 1140(C-380\cdot10^{-9})-20\sum_\ell Z_\ell+\mathcal L .
```

The exact comparison against $`U`$ gives

```math
\boxed{\quad 0\le \mathcal L < \frac{2861204983258}{2^{49}}\,(5.919-V).\quad}
```

In particular $`V\le5`$. The displayed allowance is deliberately rounded outwards and its strict comparison is tested using rationals.

### Polynomial verification

Ordinary radial comparisons use the integer Bernstein method. For the new edge terms, certify degree-25 Chebyshev approximations $`M_j(t)`$ of $`f(t)^j`$, $`j=1,3,5,7`$, with error $`\epsilon_j`$ by multiplying both sides by the positive $`j`$-th chord power. Each factor has relative error at most $`d_j=(5/4)^j\epsilon_j`$ since $`f>4/5`$ on hull edges. On the Gram domain $`|\chi|\le1`$, so

```math
\left|\chi^j-(1+t-x-y)^jM_j(x)M_j(y)\right|\le d_j(2+d_j).
```

The signs in $`F`$ are accounted for by absolute coefficients in the error. This gives per-variable degree at most 32. Tensor Bernstein coefficients are formed over the rationals, rounded down for slack and up for the Gram determinant. The integer kernel searches for a nonnegative multiple of the latter dominated by the former. It charges an explicit loss on any remaining leaf. All acceptance tests use the exact coefficients, independently of numerical fitting.

## 11. Enumeration by contraction and splitting

Call a simple sphere triangulation eligible if it has at least six vertices and every three-cycle is a face. The construction below starts at the octahedron. It does not impose the final valence bounds on intermediate orders.

Each link in an eligible sphere triangulation is an induced cycle. In fact, a chord of a link gives a nonfacial triangle with the central vertex. A degree-three vertex would have a separating link triangle. There are no four-cliques because a sphere triangulated by a tetrahedron has no room for any other vertex without subdividing a face. At order six, all degrees are four by Euler, so the graph is the octahedron.

For any larger eligible triangulation some edge lies on no induced four-cycle. If there are such cycles choose a closed side of one with a minimal number of interior vertices. It contains at least one, since a triangulated disk without interior vertices would have a boundary chord. Its interior vertices are connected. Every triangular cell meets the interior, and each shared internal edge meets it too, so connectivity follows by using the dual of the disk. If two interior vertices are adjacent, an induced four-cycle through their edge could not reach the exterior, since entry and exit need two boundary vertices. The side inside the disk would have fewer interior vertices, contradicting minimality. Thus this edge works.

In the one-vertex case the disk is a wheel. If every spoke is in an induced square it must use the opposite rim vertex and a vertex on the other side. Consecutive spokes force two paths of length two between alternating rim pairs outside the disk. Their middle vertices must coincide by planarity. The four exterior spoke triangles are facial, so this is the octahedron. If there is no induced square anywhere the conclusion holds for every edge.

Contract the chosen edge and coalesce the two duplicated incident edges. Its two common neighbors are the two opposite vertices of its faces. Any new nonfacial triangle through the contraction vertex would come from one neighbor exclusive to each old endpoint, with those neighbors adjacent. This is precisely a forbidden induced square. The other triangles remain facial. Conversely, split a vertex by choosing two nonconsecutive link vertices, duplicating them as neighbors of both new endpoints, moving the interior of one link arc to the new vertex and joining the endpoints. This undoes the contraction, preserves eligibility and covers both choices of link arc up to relabelling.

### Working backwards on degree counts

Section 10 applies before individual maps are generated. We require degree 4 to 7, with $`n_4+n_7\le5`$. There are twelve more units of positive curvature than negative curvature, in the convention that a degree-$`d`$ vertex contributes $`6-d`$. Equivalently, on twenty vertices

```math
n_6=8+n_4-2n_7,\qquad n_5=20-n_4-n_6-n_7 .
```

Start with every nonnegative solution of these integer equations. Work backwards by one contraction at a time, keeping only histograms of the degrees.

In the octahedron construction, the contracted edge is in exactly two faces. If its ends have degrees $`x,y`$ and their two common neighbors have degrees $`s,t`$, contract the ends to degree $`x+y-4`$ and lower $`s,t`$ by one. The four vertices must be drawn without replacement. Enforce the minimum four and the immediate simple-graph maximum at each order. No adjacency assumption is needed in this backwards step. Thus the lists may contain unrealizable histograms but include every ancestor along every required contraction path. `reach.h` computes these sets, storing five bits per degree count.

In the forward generator, a split at degree $`d`$ between link positions $`s,r`$ creates degrees $`2+r-s`$ and $`2+d-r+s`$ and increments the degrees of the two shared neighbors. Discard a proposed split if its resulting histogram is missing from the backwards list. This preserves at least one construction of each required triangulation. The initial octahedron is explicitly checked. The graph key consists of a full permuted adjacency matrix and is used only after testing the histogram. Equal keys prove isomorphism by composition of the permutations.

The file `leaner/accepted.bin.xz` provides the proposed order and labelling. The checker regenerates the graphs and compares sets of full permuted adjacency matrices. A key collision requires equality of all entries of those matrices and thus proves isomorphism. Extra inequivalent choices of labels could only duplicate work. The proposed file contains exactly **33,493** matrices and every required construction is covered.

### Partition of the census

For each matrix, encode the upper triangle in the order $`(0,1),(0,2),(1,2),\ldots,(18,19)`$ of graph6. Each key occupies 33 bytes before the newline. There are three disjoint sets.

| Set | Number of keys | Comparison |
|---|---:|---|
| Individual | 13,664 | One Legendre bound per hull |
| Pilot | 4 | Subdivision in chord length |
| Face | 19,825 | Two rounds of joint face comparisons |

The partition is checked against the adjacency matrices before using any list. Every key in the face queue occurs in the census. The four pilot trees are identified by their full keys and lie outside that queue. All other matrices must pass an individual comparison. The earlier 91,536-row file retained for indexing does not serve as the coverage proof.

## 12. Individual inequalities and the four pilot trees

### Three different pair tests

Let $`T`$ denote a triangulated convex hull, $`G`$ the threshold graph at $`.425`$, and $`b=.778`$. The hull and angular proofs are here and here.

1. A hull edge has interval $`[l,b]`$, $`l=.273608`$. Every other pair has upper endpoint $`.455`$. If the pair is not opposite any hull edge (the other two vertices of its incident triangles), lower the upper endpoint to $`.425`$ by the unique crossing theorem.
2. With zero common hull neighbors lower the nonedge cap to $`.19`$. Indeed a larger product up to $`.455`$ would, by the gap proof, require a common $`.455`$ contact. Both such edges must be in $`T`$.
3. For any nonedge with $`c>0`$ common hull neighbors, take $`m=\min(c,4)`$ of them and let $`z`$ be their sum. Then $`(x_i+x_j)\cdot z\ge 2ml`$ and $`\|z\|^2\le m(1+(m-1)b)`$. Use $`t_{ij}\ge 2ml^2/(1+(m-1)b)-1`$.

The lower bound in step 3 also applies at any other graph threshold with the corresponding value of $`l`$. The much smaller no-common cap $`.025`$ only belongs to $`G`$. Applying it to a pair with zero common neighbors in $`T`$ without further deductions would be unjustified.

### Exact energy check

For $`Z_k=F_k^T F_k`$, the addition formula makes $`\sum_{ij}(Z_k)_{ij}P_k(x_i\cdot x_j)`$ nonnegative. Subtract these terms from the energy and minimize separately over closed pair intervals. For chords $`r=\sqrt{2-2t}`$ this gives

```math
E\ge-\sum_{k=1}^6\operatorname{tr}Z_k+
 \sum_{i<j}\min_{r\in I_{ij}}\left(r^{-1}-2\sum_{k=1}^6 (Z_k)_{ij}P_k(1-r^2/2)\right).
```

The row counts are $`9,3,4,3,2,4`$. A whole-graph witness thus has 500 small integers in units $`2^{-15}`$. The compact route proposes the entries using `sieve/proposal.cpp`. Both routes use the interval indices computed by `sieve/individual.cpp` from the exact adjacency masks and the integer test `check_bound` in `sieve/legendre.cpp`.

`table.py` rounds chord endpoints out in billionths by integer square roots. After clearing $`r`$ the numerator has degree 13. On each of 16 equal chord segments (32 in the trees), divide its Bernstein coefficients by the corresponding positive coefficients of $`r`$. The quotient is a convex combination of these ratios. A table rounds the constant and six basis contributions down in units $`2^{-26}`$. A negative integer multiplier requires an additional deduction of its magnitude, since flooring a basis value can increase its product by a negative number. Each table entry has magnitude at most $`2^{28}`$ and the sum of absolute multipliers including $`2^{30}`$ is below $`2^{34}`$. A row fits signed 64 bits and the full energy sum uses signed 128 bits. The final division rounds down to $`2^{-42}`$ and comparison against $`U`$ is strict.

In the stored route each of the 13,664 successive records contains 500 signed 16-bit integers. The check associates them with the graph in the same position of the verified partition. It requires the smallest lower bound to exceed $`U`$. In the compact route numerical proposals are rounded and submitted to precisely the same test. In the stored calculation the smallest certified lower bound was

```math
\frac{663584159051826}{2^{42}}> U.
```

### Subdivision in chord length

The tree format is the 33-byte graph6 key followed by a preorder stream. A branch stores a pair index and a strictly interior grid cut, a leaf stores 1,000 factor bytes, and an impossible node stores a contradiction tag. `verify_trees.py` redoes each narrowing, covers both closed children and requires consumption of the entire stream. The angular matching implications used by `tighten` only force an individual flip choice when the opposite pair has a unique shared edge. Chord boundaries are rounded out. At a grid test for strict weakness, a rational chord cannot equal $`\sqrt{1.15}`$.

To see why the propagation is safe, let an edge be weak throughout a cell. In both incident triangles the other sides are then contacts by Section 8. If an opposite pair is known to be a contact and it has just one possible crossed edge, that edge is weak with product above $`.370`$ and each side is a contact. Conversely, if this unique crossed edge is already strong or its product is at most $`.370`$, the opposite pair cannot be a contact. Restricting the grid by these implications, always rounding outwards, leaves 24 terminal comparisons across the four trees.

## 13. Sharper intervals from cap occupancy and crossings

Fix a stationary configuration of twenty distinct unit vectors with unordered Coulomb energy at most $`U=150.881568334`$. Write $`b=0.778`$, $`h=0.798`$, $`l=0.273608`$, and $`a=0.425`$. Use the pair bound and noncrossing theorem, the triangulated hull theorem, the matching of weak edges and the common-contact implication at $`a`$. Denote a triangulated hull by $`T`$. A pair $`UV`$ is **opposite** $`XY`$ when $`UXY,VXY`$ are the faces incident to $`XY`$. Its product is $`t=U\cdot V`$.

The following intervals apply to all $`T`$ in the census. The common neighbors are in the triangulated hull throughout.

| Hull nonedge | Earlier upper bound | New upper bound |
|---|---:|---:|
| No common hull neighbor | 0.190 | **0.025** |
| No edge opposite this pair | 0.425 | **0.355** |
| At least three common hull neighbors | 0.455 | **0.365** |
| All other nonedges | 0.455 | **0.447** |

Use the strongest applicable bound. Every upper bound in the last column is strict. An opposite pair has product above $`-0.726`$ and a stronger lower bound depending on the shared edge, proved below. An absent $`0.425`$ contact can flip only a hull edge with product above $`0.388`$. All four sides of the flip have products above $`0.474`$. These improvements require no subdivision of individual hull cases.

### Cap and star bounds

| Hypothesis excluded | Energy lower bound, rounded down |
|---|---:|
| Some unit direction has five products at least $`0.790`$ | $`150.905054669`$ |
| Two products at one vertex are each at least $`0.740`$ and their mean is at least $`0.765`$ | $`150.882635448`$ |

Both use the one-pole summation, including the Legendre diagonal charges, the directed force corrections and the rooted Gram squares. The same polynomial check applies with the following changes.

**Five in a cap.** Mark the direction as an uncharged twenty-first point. The five occupants form class $`A`$, and the other fifteen real points form class $`B`$. Each occupant has pole product at most $`0.99999`$. Otherwise its chord distance to the pole is below $`\sqrt{0.00002}`$, so its product with any other occupant exceeds $`0.790-\sqrt{0.00002}>b`$. For two occupants of pole products $`u,v`$, the cosine between projected directions is at most

```math
\frac{b-uv}{\sqrt{(1-u^2)(1-v^2)}}\le
 \frac{b-0.790^2}{1-0.790^2}<\frac12.
```

The first expression decreases in either variable since $`bu-v<0`$ and $`bv-u<0`$. Six occupants are impossible by the six angular gaps. Hence products on $`B`$ are at most $`0.790`$. This justifies the two pole domains in `five.json`. The triple multiplicities are $`10,75,105,1140`$. The pole has no energy and no force. Its direction is still allowed in the multiplier at a real root. For that multiplier the Chebyshev absolute bound is extended to the rescaled value at $`0.99999`$.

**Two large products.** Use a real pole, two marked neighbors and seventeen other labels. The triple multiplicities are $`1,34,136,969`$. The charge $`\mu`$ in `two.json` subtracts $`\mu\sum_{i\in A}(t_{Pi}-0.767)`$. The final test deducts $`2\mu(0.767-0.765)`$ and all Bernstein subdivision losses. Since $`2(0.765)-b>0.740`$, it proves the unconditional inequality

```math
\frac{W\cdot X+W\cdot Y}{2}<B=0.765
```

for any three distinct labels. Likewise the marked-star test of Section 7 implies that any three products at one vertex sum to less than $`2.247`$ because $`2.247-2b>0.69`$.

### Weighted crossing estimates

Suppose a hull nonedge $`UV`$ has product $`t\ge a`$ and crosses the hull edge $`XY`$. For the two chord segments at the crossing use

```math
y=((1+A)U+(1-A)V)/2,\quad z=((1-C)X+(1+C)Y)/2=ky,
```

where $`k\ge1`$ by convexity. Write $`p=(1+t)/2`$, $`s=|A|`$, $`r=p+(1-p)s^2`$, $`q=(1+X\cdot Y)/2`$. The original argument gives

```math
s\le\frac{b-p}{1-p}\le D_0,\qquad |C|\le D_0=\frac{b-p}{1-b}.
```

Every side product is at most $`b`$ and the mean of two at a common endpoint is below $`B`$. Thus each weighted product of one endpoint with the other chord combination is at most $`b'=B+(b-B)D_0`$. For instance the weights of $`z`$ are a convex combination of equal weights and a single endpoint, with endpoint weight $`|C|`$. The same argument applies to $`y`$ with endpoint weight $`s`$.

Repeat the chord argument using $`b'`$ for these four inequalities. In detail $`k(p+(1-p)s)\le b'`$, $`k^2r=q+(1-q)C^2`$ and $`(k^2r+|C|)/(1+|C|)\le kb'`$. Since $`k\le1/\sqrt p`$, the derivative of $`(kb'-k^2r)/(1-kb')`$ has negative numerator $`b'-2kr+k^2b'r`$. Hence

```math
d=\frac{b'-p}{1-p},\quad s\le d,\qquad
 |C|\le\frac{d-s^2}{1-d}\le D=\frac{b'-p}{1-b'},\qquad
 X\cdot Y\ge2\frac{p-D^2}{1-D^2}-1 .
```

Use the bounds only while $`p\le b'`$, since larger $`p`$ is impossible. The right side increases with $`p`$, as $`b'`$ and $`D`$ decrease. At $`t=0.447`$ it exceeds $`0.425`$, contradicting the noncrossing theorem. At $`t=0.425`$ it exceeds $`0.388`$.

For either $`W=U,V`$, $`W\cdot X\ge b-2(b-k(p-(1-p)s))/(1-C)`$. Put $`p_0=(1+a)/2`$ and $`d_0=(0.769-p_0)/(1-p_0)`$. We have $`b'<0.769`$, $`s\le d\le d_0`$. The quantity subtracted from $`b`$ is at most

```math
2\frac{(b-p_0+(1-p_0)s)(1-d_0)}{1-2d_0+s^2}.
```

This is increasing on $`[0,d_0]`$ by the scalar derivative comparison in the checker. At $`s=d_0`$ it is below $`b-0.474`$. The other two sides follow by swapping $`X,Y`$.

### A unique crossing above 0.355

Take $`0.355\le t<0.447`$ and set $`P=(U+V)/2`$, $`p=\|P\|^2`$. No label lies on the short arc $`UV`$, since $`\sqrt p>b`$. The hull triangulation forces at least one proper crossing. If there are two or more, consecutive crossings involve edges $`XY,XZ`$ of a common face. All five labels are distinct. Choose the unit normal $`n`$ to $`U,V`$ with $`\gamma_X=n\cdot X>0`$. Then $`\gamma_Y,\gamma_Z<0`$. For any of these three labels put $`m_W=P\cdot W`$ and $`v_W=(U-V)\cdot W/2`$.

Put $`\lambda=(p-m_X)/\gamma_X`$. The vector $`P+\lambda n`$ has product $`p`$ with $`U,V,X`$. It has product at least $`p`$ with $`Y`$ and $`Z`$ as well. Indeed each crossed chord has a convex combination equal to $`k`$ times a combination of $`U,V`$ with $`k\ge1`$.

If $`\lambda\le0`$, then $`m_X\ge p`$ and $`|\lambda|=(m_X-p)/|\gamma_X|`$. If $`\lambda>0`$, then $`m_Y\ge p`$ and $`|\lambda|\le(m_Y-p)/|\gamma_Y|`$. Thus for some $`W`$ of $`m_W\in[p,B]`$,

```math
|\lambda|\le\frac{B-p}{|\gamma_W|},\qquad
 \gamma_W^2=1-\frac{m_W^2}{p}-\frac{v_W^2}{1-p}
 \ge1-\frac{B^2}{p}-\frac{(b-B)^2}{1-p}.
```

Use $`|v_W|\le b-m_W`$ and the decrease of the resulting lower bound for $`m_W\ge p>bp`$. The checker uses $`p_0=(1+0.355)/2`$, $`p_1=(1+0.447)/2`$ in the denominators $`p`$ and $`1-p`$, respectively. It proves

```math
\frac{p}{\sqrt{p+\lambda^2}}>0.790.
```

The normalization of $`P+\lambda n`$ would therefore give five products above $`0.790`$. This is impossible by the new cap certificate. The single crossed edge must have faces with third vertices $`U,V`$, proving the claim about pairs that are opposite no edge.

### Refinement by common-neighbor count

**At least three.** It suffices to treat a pair $`UV`$ with $`t\ge0.365`$. Its arc contains no label. Two common hull neighbors $`Z,W`$ lie on the same side of the great circle. Central projection with normal $`U+V`$ places both two-edge paths over the same base. Their edges do not cross, so the two triangles on that base are nested. Write $`W`$ for the inner vertex. Set $`p=W\cdot U`$, $`q=W\cdot V`$, $`r=W\cdot Z`$. Each is at least $`l`$, the last inequality following from the representation of $`W`$ as a normalized positive combination of $`U,V,Z`$.

The angle calculation for hull three-cycles at $`W`$ still applies to the two supported sides $`UZ,VZ`$. With

```math
\alpha(x)=\arccos\begin{cases}
 \sqrt{(h^2-x^2)/(1-x^2)},&x\le h^2,\\
 \dfrac{h}{\sqrt{1-h^2}}\sqrt{\dfrac{1-x}{1+x}},&x\ge h^2,
 \end{cases}
```

the gap between the projections of $`U,V`$ is at least $`2\pi-S`$ for $`S=\alpha(p)+\alpha(q)+2\alpha(r)`$. Hence $`\pi\le S\le2\pi`$ and

```math
t\le pq+\sqrt{(1-p^2)(1-q^2)}\cos S.
```

The cap and star tests bound $`p+q\le2B`$ and $`r\le\min(b,2B-p,2B-q,2.247-p-q)`$. The checker subdivides $`[l,b]^2`$. It uses the increase of $`\alpha`$ and of cosine on $`[\pi,2\pi]`$ to bound the last expression by less than $`0.365`$ on every box. An upper angle sum below $`\pi`$ represents an impossible box.

**None.** If $`t\ge0.025`$, then $`t<0.447`$ and the gap theorem supplies a common contact $`Z`$ at threshold $`0.425`$. At least one of $`UZ,VZ`$ is missing from the hull. Take $`UZ`$ missing. At $`Z`$ its direction is strictly inside the sector of a hull face $`ZXY`$, since $`UZ`$ crosses $`XY`$. Both $`UX,UY`$ are hull edges, so neither $`VX`$ nor $`VY`$ is a hull edge. The direction of $`V`$ is outside the sector, since a second missing edge using it would be the same opposite diagonal. Follow the shorter tangent angle from $`U`$ to $`V`$ and name the first boundary ray $`X`$. Set $`u=U\cdot Z`$, $`v=V\cdot Z`$, $`x=X\cdot Z`$. They belong to $`[0.425,0.447]`$, $`[0.425,b]`$, $`[0.474,b]`$, respectively. The angle at $`Z`$ is at least

```math
\arccos\frac{b-ux}{\sqrt{(1-u^2)(1-x^2)}}
 +\arccos\frac{0.447-vx}{\sqrt{(1-v^2)(1-x^2)}} .
```

The upper cosine expressions attain maxima at box corners since the derivative in one variable has the sign of a positive multiple of that variable minus the other variable. The checker uses the cosine addition law, with directed rational square roots, to conclude $`t<0.025`$.

### A lower bound across each edge

For a hull edge $`XY`$ put $`p=(1+X\cdot Y)/2`$ and $`m=(X+Y)/2`$. For the face $`UXY`$ let $`n`$ be the unit supporting normal and $`s=n\cdot U=n\cdot m>h`$. Cauchy–Schwarz on the components perpendicular to $`n`$ gives

```math
U\cdot m\ge s^2-\sqrt{(p-s^2)(1-s^2)}
 \ge h^2-\sqrt{(p-h^2)(1-h^2)}.
```

Also $`U\cdot m\ge(l+a)/2`$, because two weak edges cannot share a face. The same estimates hold for the other face vertex $`V`$. Put $`w(p)`$ equal to the maximum of these two lower bounds. Then

```math
U\cdot V\ge2w(p)^2/p-1>-0.726.
```

The last inequality uses $`p\le(1+b)/2`$. For example, an edge of product at most $`0.300`$ forces its opposite product to be above $`-0.009`$. One can intersect these bounds simultaneously across all edges with the same opposite pair. The pairwise formula is stronger than the global floor used in the face pilot.

### Distances four and five

The bound with no common hull neighbor gives $`t<0.025`$ at graph distance at least three. It can be iterated. The exact geometric test also proves

```math
d_T(U,V)\ge4\ \Longrightarrow\ t<-0.347,
 \qquad d_T(U,V)\ge5\ \Longrightarrow\ t<-0.730.
```

This argument works on labels of the hull and uses no path selection in the threshold graph.

Suppose all hull neighbors of $`U`$ have products with $`V`$ below $`m`$, and $`T_0\le t<m`$. Use $`(T_0,m)=(-0.347,0.025)`$ or $`(-0.730,-0.347)`$. The tangent ray of $`V`$ at $`U`$ lies in the closed sector between two consecutive hull neighbors $`A,B'`$ with spoke products $`u,v`$. Their angles to the ray add up to the face angle at $`U`$, which is at most $`\alpha(u)+\alpha(v)`$. The first angle has cosine at most

```math
C(t,u)=\frac{m-tu}{\sqrt{(1-t^2)(1-u^2)}}
```

and similarly for the second.

When $`m<0`$, $`C`$ increases in $`u`$ since $`mu-t>0`$. Enlarge the two spoke products, preserving $`u,v\le b`$ and $`u+v\le2B`$, until their sum is $`2B`$. Now $`u,v\ge2B-b`$ so $`C`$ decreases in $`t`$ by $`mT_0<2B-b`$. When $`m>0`$, first decrease $`t`$ to $`T_0`$ since $`mt-u\le m^2-l<0`$, then increase the spokes since $`mu-T_0>0`$. Both operations also permit larger support angles. Thus it suffices to test $`t=T_0`$, $`x+y=2B`$, $`B\le x\le b`$. On 130 subintervals bound both arguments above, then apply the two-angle cosine identity. Even with this outward rounding the lower bound on the sum of angles to the ray exceeds the upper bound on the face angle. This proves the claimed implications, since any neighbor of a vertex at distance at least $`d`$ is at distance at least $`d-1`$.

## 14. Joint comparisons on triangles

The hull proof and matching lemma supply a simple triangulation with exactly 54 edges. Every three-cycle is a face. Put $`l=.273608`$, $`b=.778`$, $`h=.798`$ and $`U=150.881568334`$. Every edge product belongs to $`[l,b]`$. At most one edge in each face has product below $`.425`$. No isomorphism with a specific contact graph is assumed.

### Summation

For $`f(t)=(2-2t)^{-1/2}`$ and Legendre polynomials $`P_k(1)=1`$, choose matrices $`F_k`$ of 20 columns and respectively $`9,3,4,3,2,4`$ rows. Define

```math
Z_k=F_k^T F_k,\qquad C_{ij}(t)= f(t)-2\sum_{k=1}^6 (Z_k)_{ij}P_k(t).
```

The addition formula gives $`[P_k(x_i\cdot x_j)]\succeq 0`$. Thus $`E\ge-\sum\operatorname{tr}Z_k+\sum_{i<j}C_{ij}(t_{ij})`$. For every nonedge take a lower bound on $`C`$ over its own interval. The first calculation uses the intervals of Section 12. The second uses the cap and crossing improvements of Section 13. In the latter calculation a nonedge has upper bound $`.025`$ for zero common neighbors, $`.355`$ if it is opposite no edge, $`.365`$ for at least three common neighbors and $`.447`$ otherwise, taking the strongest applicable bound. An opposite pair has lower bound $`-.726`$. For nonopposites with $`m>0`$ common neighbors the lower bound is $`2ml^2/(1+(m-1)b)-1`$ with $`m`$ capped at four. The C++ graph decoder constructs all these types from adjacency.

For each edge $`e`$ choose a signed function $`H_e`$ and a nonnegative function $`D_e`$,

```math
H_e(t)=\sum_{r=1}^4 h_{er}T_r\left(\frac{2t-l-b}{b-l}\right),\qquad
 D_e(t)=\sum_{r\in\{1,3,5,7\}} d_{er}\left(\frac{b-t}{b-l}\right)^r,\quad d_{er}\ge0.
```

Here $`T_r`$ is Chebyshev of the first kind. The first calculation uses $`D_e=0`$. Assign signs $`-1,+1`$ to the two incident faces, in the order encountered by the decoder. Give every vertex a signed angle multiplier $`\mu_i`$.

On a triangle $`A`$, let $`u`$ be the product across the edge $`e`$ opposite $`i`$, and $`v,w`$ the other two. Define

```math
\begin{aligned}
 \Delta&=1-u^2-v^2-w^2+2uvw,&
 R&=\Delta-\frac{2h^2}{1-h^2}(1-u)(1-v)(1-w),\\
 \theta_i&=\arccos\frac{u-vw}{\sqrt{(1-v^2)(1-w^2)}},&
 \chi_e&=(1+u-v-w)f(v)f(w).
\end{aligned}
```

Take a lower bound $`B_A`$ for

```math
\sum_{(i,e)\text{ opposite in }A}
 \left(\tfrac12 C_e(u)+\sigma_{Ae}H_e(u)+\mu_i\theta_i-D_e(u)\chi_e\right)
```

on the three edge intervals with $`R\ge0`$ and the weak-edge restriction. Then

```math
E\ge-\sum_k\operatorname{tr}Z_k-2\pi\sum_i\mu_i
 +\sum_{ij\notin T}\inf C_{ij}+\sum_A B_A .
```

Indeed $`R\ge0`$ follows from the face plane distance. Radial projection gives a spherical triangulation. Each face occupies the smaller tangent sector at each vertex because its supporting plane separates it strictly from the origin. All sectors at a vertex sum to $`2\pi`$, so the multiplier can have either sign. Across a shared edge the two $`H_e`$ terms cancel. The two $`\chi_e`$ terms have nonnegative sum by the paired-face inequality, including coplanar faces. Their common nonnegative multiplier can depend on the shared product. This last detail substantially strengthens the test.

### Checking the lower bounds

The intervals between $`l,.425,.56,.675,b`$ are each partitioned into $`n/4`$ equal bins for $`n=8,16,32,64`$. Assign an internal breakpoint to the bin on its right and include $`b`$ in the last bin. All estimates on an assigned bin hold on its closure. This convention handles equality at $`.425`$ even in a restricted tree. The layers are nested. Every face starts at all $`8^3`$ combinations, skipping only those outside the branch ranges, those with two weak bins and those ruled out by the support condition below.

**Radial parts.** On an edge bin, with midpoint $`c`$ and $`s=(t-c)/(1-c)`$, use the lower polynomial

```math
\tfrac12 f(c)(1+s/2+3s^2/8+5s^3/16).
```

The fourth derivative is positive on the segment from zero to $`s`$. The polynomial in parentheses is positive for $`|s|<1/2`$, so rounding $`f(c)`$ down by integer square root is valid. Convert this term, $`-P_k`$ and the Chebyshev transfers to degree-six Bernstein form over the bin using rational arithmetic. After combining terms let $`g_0,\ldots,g_6`$ be lower coefficients. Lower the line from $`g_0`$ to $`g_6`$ by the maximum positive deficit of $`g_j`$ from that line at $`j/6`$. The resulting affine function is a lower bound by Bernstein positivity and linear reproduction. For nonedges the chord calculation uses 32 segments. Divide the Bernstein coefficients of the numerator by the corresponding positive coefficients of the chord denominator. The function is a convex combination of these ratios.

**Support condition.** Write $`m_c`$ for the eight trilinear weights at a point in a cube of widths $`w_1,w_2,w_3`$. The polynomial $`R`$ has a term $`-t^2`$ in each variable and its remaining part is multi-affine. Therefore

```math
R\le \sum_c m_c R_c+\tfrac14\sum_{i=1}^3 w_i^2 .
```

Use outward upper bounds $`r_c`$ for $`R_c+\sum w_i^2/4`$. A feasible point requires $`\sum m_c r_c\ge0`$. If all eight are negative discard the cube. On the other retained cubes the vertex minimum of $`\Delta`$ is verified positive. It bounds $`\Delta`$ below throughout by separate concavity.

**Angle and edge corrections.** If the second derivative in a coordinate has upper bound $`M`$, linear interpolation minus $`\max(M,0)w^2/8`$ bounds the function below. The error follows by comparison with a parabola vanishing at the endpoints. Apply this one coordinate at a time. The interpolation operators preserve order and constants, so the three losses add. For a negative angle multiplier apply the same rule to the negative angle. The derivatives used are

```math
\theta_{uu}=(vw-u)\Delta^{-3/2},\qquad
 \theta_{vv}=\frac{2vw-u(1+v^2)}{(1-v^2)^2\sqrt\Delta}
 +\frac{(w-uv)(v-uw)}{(1-v^2)\Delta^{3/2}}.
```

Exchange $`v,w`$ to get the second derivative in $`w`$. Each summand is bounded separately in the requested direction, using the positive lower bound on $`\Delta`$ in denominators. With $`L=1+u-v-w`$, $`d=1/(b-l)`$, $`z=d(b-u)`$ and $`J=-z^p L f(v) f(w)`$,

```math
J_{uu}=(2pd z^{p-1}-p(p-1)d^2 z^{p-2}L)f(v)f(w),\quad
 J_{vv}=z^p(4(1-v)-3L)f(v)^5 f(w).
```

Omit the second term for $`p=1`$. The last derivative again follows by exchange. Arb interval evaluations enclose the entire bin and the code checks endpoint inclusion.

**Cube bound.** The radial lines and the corrected angular and edge terms give lower values $`g_c`$ at the eight corners with true face cost at least $`\sum m_c g_c`$. Allow all probability vectors $`m`$ satisfying $`m\cdot r\ge0`$. The linear minimum occurs at a feasible pure point or a two-point mixture on the boundary of this single half space. Enumerate these with downward integer division. A pair with the infeasible endpoint no cheaper than the feasible endpoint need not be tested.

Keep the smallest fine-cube lower bound encountered so far. Skip a coarser cube only when its lower bound is already at least this running minimum. The running minimum can only decrease. If no cube survives for a restricted face, that branch is empty. This procedure never requires the minimizing corners to be jointly realizable across faces.

### Integer arithmetic and coverage

All accepted data are integers. The 500 factor entries have 21 fractional bits, the 20 angle weights and 216 nonnegative coefficients have 26, and the 216 transfer entries have 28. Store the nonnegative coefficients last. Products forming $`Z_k`$ use exact accumulation before rounding down to 28 bits. Since $`|P_k|\le1`$, this costs at most $`12/2^{28}`$ per nonedge and $`6/2^{28}`$ per edge incidence. Basis coefficients rounded down to 26 bits cost one unit times the absolute value of each negative multiplier. Both deductions occur before taking minima. Geometry is stored at 24 bits, with upward rounding of $`R`$, of $`z^p\chi`$ and of losses. For angles the floor is used with a two-unit allowance of either sign checked at every corner. The bounds $`6746518852<2\pi\,2^{30}<6746518853`$ are checked by Arb.

Energy has 36 fractional bits. The comparison with $`150881568334/10^9`$ is strict by cross multiplication. Factor magnitudes, angle weights and nonnegative coefficients are individually bounded by one. The radial coefficient vector has scaled 1-norm at most $`12\cdot 2^{28}`$ and the largest scaled basis magnitude is at most $`2^{28}`$. Their product is below $`2^{60}`$ including the rounding deductions. Angular and edge products before conversion have magnitude below $`2^{26}2^{27}`$ for values and $`2^{26}2^{28}`$ for losses, with at most 15 terms of each kind. Bernstein line adjustments and sums fit signed 64 bits. Two-point interpolation numerators, the trace sum, the total and the final comparison use signed 128-bit arithmetic or Python integers. The checkers require enabled assertions and C++20 signed shifts.

The reader reads one bit-valued byte per input graph, followed on a successful record by 736 or 952 signed little-endian 32-bit entries. It decodes the graph independently. A failed comparison aborts. A zero flag keeps the input graph unchanged. Both output lists are compared byte for byte with the supplied complements. The tree checker uses a 34-byte graph6 line followed by a preorder tree. A B node contains two bytes for the zero-based lexicographic hull-edge index and the internal fine-bin cut, then the upper and lower subtrees in this order. An L node contains the 952 entries. Every root covers all 64 bins on all 54 edges. Both children are checked, and trailing data are forbidden. The ledger checks the source line and the full key, uniqueness, subset relations and final list. Each selected file proves an entire hull exclusion.

### Resulting partition

Of 19,825 keys, 13,227 pass the first comparison. The signed edge weights and sharper domains exclude 6,205 of the 6,598 remaining. Of the 393 survivors, 294 have a single additional bound and 93 require a nontrivial tree. In total these 387 certificates have 4,270 leaves. This leaves exactly the following source rows, in the order of `day/index.tsv`.

| Source row | Disposition | Section |
|---:|---|---:|
| 34560 | Local uniqueness on the reference hull | 18 |
| 34744 | Strengthened three-point inequality | 20 |
| 47496 | Strengthened three-point inequality | 20 |
| 48704 | Subdivision and an involution | 15 |
| 48705 | Subdivision | 15 |
| 48736 | Direct three-point inequality | 20 |

The reference is identified by its full hull adjacency in the numbering of Section 2. None of the other five keys is removed on the basis of its similarity to that adjacency.

## 15. Closing two hulls by interval propagation

We exclude rows 48704 and 48705. Each initial cut is proved on its entire restricted interval, then propagated using only symmetries preserving the intervals already proved.

| Hull | Initial cuts | Mandatory contacts after cuts | 64-bin leaves | 128-bin leaves | Open |
|---|---:|---:|---:|---:|---:|
| 48704 | 54 | 35 | 569 | 327 | 0 |
| 48705 | 77 | 45 | 102 | 53 | 0 |

The smallest certified excesses over the energy ceiling, including the initial cuts, have numerators $`181247492722176`$ and $`278225492722176`$, respectively, over the common denominator $`10^9\cdot2^{36}`$. The first tree for 48704 has 96 unresolved boxes. The second stage reduces them to 68 nonempty intersections and excludes those with 98 more leaves, already included in the table.

### Pair bounds from a marked edge

Write $`s_{ij}=x_i\cdot x_j`$, $`b=0.778`$, $`l=0.273608`$, $`H=0.798^2`$. The spherical cap and crossing bounds give the following first intervals on nonedges.

* Products are below $`0.355`$ if the pair is not opposite any edge, below $`0.365`$ if it has at least three common hull neighbors, and below $`0.447`$ in all cases. Opposite pairs have products above $`-0.726`$.
* Graph distances at least three, four or five give upper bounds $`0.025,-0.347,-0.730`$, respectively.
* A hull nonedge with product at least $`0.425`$ must cross a hull edge with product in $`(0.388,0.425)`$. It is the opposite pair of that edge and all four sides have products above $`0.474`$. Therefore if no source can satisfy these necessary conditions, lower the nonedge cap to $`0.425`$.

For hull edge $`ij`$ let $`L_{ij},R_{ij}`$ be its current lower and upper product bounds. They are updated separately at every leaf. For any nonedge $`ij`$, add the $`m`$ largest values of $`L_{iz}+L_{jz}`$ over common hull neighbors $`z`$ to obtain $`A_m`$. Cauchy–Schwarz against the sum of those $`m`$ unit vectors gives

```math
s_{ij}\ge \frac{A_m^2}{2m(1+(m-1)b)}-1.
```

Use all available values of $`m`$.

For every edge $`xy`$ with faces $`ixy,jxy`$, put $`P=(1+R_{xy})/2`$. For $`v\in\{i,j\}`$ define

```math
B_v=\max\left\{L_{vx}+L_{vy},\ l+0.425,\ 2H-2\sqrt{(P-H)(1-H)}\right\}.
```

If $`R_{xy}<0.425`$, also take the maximum with $`2\cdot0.425`$. Then

```math
s_{ij}\ge\frac{(B_i+B_j)^2}{8P}-1.
```

Indeed $`x_v\cdot(x_x+x_y)\ge B_v`$. The second entry follows from at most one weak edge per face. The third follows by resolving the face vertex and edge midpoint into components parallel and perpendicular to the supporting normal. The normal component $`a`$ of each vector is above $`0.798`$. Their dot product is at least $`a^2-\sqrt{(P-a^2)(1-a^2)}`$. The bound on $`s_{ij}`$ follows by taking the dot product of $`x_i+x_j`$ with $`x_x+x_y`$, whose squared norm is at most $`4P`$. The checker rounds each square root upward by integer square root at scale $`10^{12}`$. It then rounds the nonedge product intervals outward to a grid of step $`1/4096`$.

### Exact lower bound

The face comparison applies with its six labelled Legendre matrices $`Z_k=F_k^T F_k`$, signed vertex angle multipliers, opposite signed Chebyshev transfers and nonnegative paired-face multipliers. Each witness has exactly 952 little-endian signed 32-bit entries with the same scaling as in that proof. The face estimates retain the full three-variable support test, the condition on weak bins, and the paired-face inequalities. The cuts always select ranges of the original 64 bins. At the finer level we simply double the cut indices and use the 128-bin table for the final cell bounds. All coarser tests start with the same full 8-bin coverage.

Each nonedge contributes a lower bound for

```math
f(t)-2\sum_{k=1}^6 (Z_k)_{ij}P_k(t),\qquad f(t)=(2-2t)^{-1/2},
```

over its current interval. In this evaluation the checker floors $`f`$ by integer square root and floors $`-2P_k`$ by rational recurrence at every grid point in the interval, at scale $`2^{26}`$. The matrix weights are rounded down at scale $`Q=2^{28}`$ as in the face proof. For both types of rounding, the earlier deductions still apply. In the product of those two scales subtract $`12\cdot 2^{26}`$ for the six matrix entries, and the sum of absolute values of the negative scaled weights for the basis entries.

Let $`v_k`$ denote the resulting scaled matrix weights. The curvature of the rounded-coefficient function in units of $`1/Q`$ is bounded by

```math
M=3Q+\sum_{k=1}^6 |v_k|(k-1)k(k+1)(k+2)/4.
```

The endpoint $`1836/4096`$ still gives $`f''<3`$. The identity $`P'_k=(2k-1)P_{k-1}+P'_{k-2}`$ gives a nonnegative Legendre expansion for $`P_k''`$. Thus $`|P_k''|\le P_k''(1)`$ and the displayed coefficients bound $`2|P_k''|`$. Linear interpolation costs at most $`M/(8\cdot4096^2)`$ in these units. In the product scale this is $`M/2`$, rounded up. Taking the smallest endpoint estimate after those deductions is valid on the whole interval. The signed 64-bit bound follows from the existing $`12Q`$ coefficient norm test, basis magnitudes at most $`2^{27}`$ and the displayed curvature bound.

The resulting lower bound at scale $`2^{36}`$ must strictly exceed $`U`$ by integer cross multiplication. If a face has no admissible cell the box is empty. If a newly computed lower product bound exceeds its upper bound the box is also empty.

### Coverage by marked cuts and trees

At the root every edge has the 64 bins between $`l,0.425,0.560,0.675,b`$, in four segments of 16 equal bins. Interior breakpoints belong to the bin on the right, and $`b`$ belongs to the last bin. All numerical bounds hold on the closures of the assigned bins. This convention places a product exactly $`0.425`$ on the strong side.

Each prefix file starts with the complete original 34-byte graph6 line. In every following record the first three bytes specify a hull edge index in lexicographic order, the endpoint to replace and a strictly interior bin index. The 952 integers that follow prove exclusion of that restricted box. The remaining endpoint range is therefore valid. For every automorphism of the labelled triangulation preserving all current ranges the same exclusion holds for the image of this edge. The verifier applies the entire orbit cut simultaneously. This use of relabelling does not equate any two actual products.

Each tree is preorder. A B node specifies an edge index and a strictly interior bin cut. The entire lower-index range comes first and the upper range second. L and H nodes supply 952 integers for final grids of 64 or 128 bins respectively. O nodes are unresolved boxes with 952 entries ignored by the verifier. A separate computation is required to close all those boxes.

For the additional intersection step let $`C_1,\ldots,C_r`$ denote the unresolved boxes in preorder. Let $`g`$ be the nonidentity graph automorphism on edge indices, checked to be an involution preserving the prefix box. If an admissible minimizer lies in a box $`C_i`$, then the relabelled minimizer must also lie in some $`C_j`$. Hence one labelling lies in

```math
C_i\cap g(C_j)\qquad(i\le j).
```

Indeed when $`i>j`$, relabel by $`g`$ and exchange the two indices. The verifier forms every such intersection by componentwise maxima of lower endpoints and minima of upper endpoints, omitting only empty intersections. The second file gives one subtree for every nonempty intersection in this prescribed order. No graph matching claims in the proof files are trusted. Both file lengths and all open-node counts are checked.

The independent check in `Verification/audit.py` enumerates both orders of the pairs of boxes. There are 125 nonempty ordered intersections. Eleven are fixed by exchange of indices. The other 114 form 57 pairs, explaining the 68 representatives.

## 16. Labelled three-point bounds and penalties

The remaining four hulls are treated by expanding rational Gram factors for the full set of twenty labels. A comparison uses all 190 pairs and 1,140 triples. Fix a nonnegative rational $`\lambda`$ and target vector $`\tau`$. The expression being bounded from below is

```math
E(Y)-\lambda\|g(Y)-\tau\|^2 .
```

For an exclusion without a penalty use $`\lambda=0`$. Given a lower bound $`B`$ and a positive $`\lambda`$, we either have $`B>U`$, which excludes the box, or obtain $`\|g(Y)-\tau\|^2\le(U-B)/\lambda`$.

Assign a singleton class to every label. At root $`i`$, project $`y_j`$ onto the perpendicular plane and take its complex coordinate $`z_{ij}`$. For $`u=t_{ij}, v=t_{ih}, w=t_{jh}`$ the angular kernel $`Q_k=\Re[(z_{ij}\bar z_{ih})^k]`$ is a polynomial by the recurrence

```math
Q_0=1,\qquad Q_1=w-uv,\qquad
 Q_{k+2}=2(w-uv)Q_{k+1}-(1-u^2)(1-v^2)Q_k .
```

Use a real vector $`\phi_{ik}(j,u)`$ of Chebyshev features of the affinely normalized product. Every matrix $`F_{ik}`$ is given by a rational Gram factor. The quadratic form of $`F_{ik}`$ at $`\sum_{j\ne i}\phi_{ik}(j,u)z_{ij}^k`$ is nonnegative, with a constant vector $`\rho_i`$ added at order zero. Expand it into diagonal and linear pair contributions $`R_{ij}`$, off-diagonal triple contributions $`2Q_k\phi^TF_{ik}\phi'`$, and a constant $`\rho_i^TF_{i0}\rho_i`$. Include both orientations in $`R_{ij}`$. Also $`[P_\ell(t_{ij})]`$ is positive semidefinite by the spherical harmonic addition formula, so its trace pairing with the rational Gram matrix $`Z_\ell`$ is nonnegative.

For each triple, the checker lower bounds the sum of its three polynomial shares $`p_{ij}^h`$ minus the off-diagonal contributions over all three roots by $`c_{ijh}`$. It subtracts sums of squares with weights 1, the normalized interval slacks and the three-vector Gram determinant. All these weights are nonnegative. It bounds the remaining polynomial below by its constant Chebyshev coefficient minus the absolute sum of the others.

For each pair let

```math
K_{ij}=\sum_{h\ne i,j}p_{ij}^h+R_{ij}+2\sum_\ell (Z_\ell)_{ij}P_\ell(t)+\lambda(t-\tau_{ij})^2 .
```

On an enclosing interval of chord lengths $`s=\sqrt{2-2t}`$ the checker bounds $`1-s K_{ij}`$ below after subtracting two weighted sums of squares, with weights $`1\pm\xi`$ for the normalized chord coordinate. The same Chebyshev coefficient test gives a lower bound $`d_{ij}`$, hence $`1/s\ge K_{ij}-\epsilon_{ij}`$ for $`\epsilon_{ij}=\max(0,-d_{ij})/s_{\min}`$. Summing and restoring the nonnegative forms gives

```math
B=\sum_{i<j<h} c_{ijh}-\sum_i\rho_i^TF_{i0}\rho_i
 -\sum_\ell\operatorname{tr}Z_\ell-\sum_{i<j}\epsilon_{ij}.
```

To verify the signs, sum the pair inequalities and subtract the penalty. The sum of the shares is at least the sum of the triple constants plus the off-diagonal root contributions. Together with the terms $`R_{ij}`$ these contributions give the sum of the root squares minus their constant terms. The Legendre contributions give the full matrix pairings minus the diagonal traces. Both full sums are nonnegative, giving the lower bound $`B`$ above.

For each supporting triangle we also allow a sum of squares multiplied by the nonnegative polynomial $`R`$ of Section 9. There is one further subtraction for edges. Its two face terms are nonnegative in sum by Section 17. Expanding one representative block per orbit reduces the stored size. The checker then checks the separate polynomial bound for every labelled triple. Thus the group used to compress the data need not be a symmetry of a competitor.

### A marked member of a pair orbit

The marked-pair test retains the entire order-12 symmetry during the numerical search. It does not impose that symmetry on a competitor. Let $`O`$ be a set of $`m`$ pairs with the same interval $`[l,b]`$, and suppose some pair in $`O`$ has $`t\le q`$. For each of the two intervals $`[l,b]`$ and $`[l,q]`$ take a polynomial $`P_0`$ and $`P_1`$ respectively, expressed in that interval's normalized coordinate. Each polynomial is a sum of squares plus $`(1-x^2)`$ times a sum of squares, hence is nonnegative on its interval.

Write $`x(t)`$ for the full coordinate and $`y(t)`$ for the restricted one. The checker adds $`P_0(x(t))/m`$ to each pair lower bound on $`O`$, and also establishes

```math
L\le\frac1m\min_{l\le t\le q}
 \left(P_0(x(t))-P_1(y(t))\right)
```

by the constant Chebyshev coefficient minus the absolute sum of the others. Therefore $`\sum_{e\in O}P_0(x(t_e))/m\ge L`$ if even one member meets the mark, and the certified energy lower bound includes $`+L`$. The marked member need not be known. `eventproof.py` computes $`L`$, and `check.py` requires a precise match of the intended orbit and cutoff before using the result.

For the six pairs in orbit 25 this gives more. Before adding $`L`$, the certified lower bound still includes $`\sum_{e\in O}P_0(x(t_e))/6`$. Thus $`k`$ products below $`q'\ge q`$ cost at least $`k`$ times a lower bound for $`P_0/6`$ on $`[l,q']`$. On $`[l,q]`$ the number $`L`$ suffices. On $`[q,q']`$ `cardinal.py` applies the Chebyshev test on subintervals of width $`1/1000`$. This gives the strict lower bounds on the sorted products in the table below.

| Rank in increasing order | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Product exceeds | .535 | .576 | .593 | .602 | .609 | .614 |

The pairs are $`(2,4),(4,7),(4,10),(5,13),(13,14),(13,19)`$. In particular all six must be strong contacts.

Once this first result is applied, the W21 witness excludes a product at or below $`.500`$ on any of $`(1,16),(6,12),(15,17)`$. Its penalized lower bound is $`150.882354338613824071`$. The same order-statistic calculation gives respective lower bounds $`.504,.558,.577`$ in increasing order for these three products.

## 17. A quadratic bound on two incident faces

For a shared edge $`AB`$ let $`p=A\cdot B`$, and on one incident face $`ABC`$ let $`u=A\cdot C`$, $`v=B\cdot C`$, $`w=1+p-u-v`$, $`N=2\sqrt{(1-u)(1-v)}`$. The signed term of Section 10 is $`\chi_C=w/N`$. For the other face $`ABD`$, use the corresponding notation. We proved $`\chi_C+\chi_D\ge0`$, including at a flat diagonal. The following lemma converts this condition into a polynomial comparison without raising the dimension of the individual face tests.

Assume $`L\le u,v\le b<1`$, put $`m=1-b`$ and $`M=1-L`$, and suppose $`m<M\le4m`$. Let $`0\le c<1/(2M)`$ and $`d\ge0`$. Then

```math
(1-p)\chi_C\ \le\ w-cw^2+d(u-v)^2
 \qquad (1)
```

holds for every real $`p`$ and all $`u,v`$ in the given square if and only if

```math
d\ \ge\
 \frac{(\sqrt M-\sqrt m)^2}
 {8\sqrt{mM}(1-2c\sqrt{mM})(\sqrt M+\sqrt m)^2}.
 \qquad (2)
```

**Proof.** Set $`x=\sqrt{1-u}`$, $`y=\sqrt{1-v}`$, $`a=x^2+y^2`$ and $`q=|u-v|`$. We have $`N=2xy`$ and $`1-p=a-w`$. Multiplying the difference between the right and left sides of (1) by $`N`$ yields

```math
(1-cN)w^2-(a-N)w+dNq^2 .
```

The leading coefficient is positive. If $`x=y`$ the other two coefficients vanish. Otherwise the discriminant condition, after cancelling $`(x-y)^2`$, is

```math
F(x,y)=8dxy(1-2cxy)-\left(\frac{x-y}{x+y}\right)^2\ \ge\ 0.
```

For fixed $`y`$,

```math
F_{xx}=-32dcy^2-\frac{8y(2y-x)}{(x+y)^4}\le0
```

because $`\sqrt{M/m}\le2`$. Symmetry gives $`F_{yy}\le0`$. Interpolating first in $`x`$ and then in $`y`$ bounds $`F`$ below by a convex combination of the four corner values. The two diagonal corners are nonnegative. The other two give the same condition (2). Conversely a failure at a mixed corner makes the quadratic negative at its minimum for some real $`p`$. This proves the equivalence. The necessity here concerns unrestricted $`p`$.

### Rational checks for the four choices in the proof

In all four cases $`b=.778`$, $`m=.222`$. Set $`n`$ as in the table. The two rational comparisons $`n^2\le4mM<(n+.001)^2`$ give $`n\le2\sqrt{mM}<n+.001`$. Clearing the positive denominator in (2), a sufficient test is

```math
R=4dn\bigl(1-c(n+.001)\bigr)(M+m+n)^2-(M-m)^2\ge0.
```

| $`L`$ | $`c`$ | $`d`$ | $`4mM`$ | $`n`$ | $`R`$ exceeds |
|---:|---:|---:|---:|---:|---:|
| .273608 | $`1/3`$ | $`1/16`$ | .645036096 | .803 | .1963 |
| .296 | .68 | .056 | .625152 | .790 | .0084 |
| .420 | .84 | .052 | .515040 | .717 | .0084 |
| .490 | .95 | .048 | .452880 | .672 | .0087 |

Thus all four majorants follow by rational arithmetic at the corners. The last three improve the first pointwise on their respective domains.

The coefficients can be selected independently on the two faces, using their certified side intervals. Add (1) across the edge. The sum of the two left sides is $`(1-p)(\chi_C+\chi_D)\ge0`$. The sum of the right sides is therefore nonnegative and may be multiplied by any **common** sum of squares in $`p`$. A single face term may be negative. This is how the labelled inequalities retain a constraint between two faces while using polynomials in only three products at a time.

## 18. Uniqueness on the reference hull

We now use the labels of Section 2. Under the permutation

```math
(0,17,13,18,12,2,3,11,9,4,19,15,10,1,8,5,16,14,7,6)
```

from the reference to source row 34560, the 54 hull edges match. The inequalities in this section require only that this triangulated hull occurs. The six orbits numbered 20 through 25 in `hullbridge/graph.json` comprise the 51 reference contacts. We first force lower bounds for every member of these orbits, then use a penalty to enter the local domain.

### Deriving the intervals

Start with the exact hull intervals and sharper nonedge caps, including the distance-four and distance-five bounds. Suppose a collection of earlier inequalities gives lower bounds $`z_{ij}`$ on hull edges. This includes the default $`l=.273608`$. Declare the edges with $`z_{ij}\ge.425`$ mandatory contacts. Every possible extra contact must be the opposite of a nonmandatory edge. If a pair cannot be such an extra contact and is a hull nonedge, intersect its interval with $`t\le.425`$. If a nonedge has no common neighbor even in the enlarged graph of all possible contacts, intersect with $`t\le.025`$ by the gap theorem.

For a nonedge $`ij`$ and each $`m`$ take the $`m`$ largest sums $`z_{iu}+z_{ju}`$ over common hull neighbors. If their total is $`s`$, the vector sum of those neighbors has norm squared at most $`m(1+(m-1)b)`$ for $`b=.778`$. Its dot product with $`x_i+x_j`$ is at least $`s`$. Thus

```math
t_{ij}\ge\frac{s^2}{2m(1+(m-1)b)}-1.
```

This remains valid if any of the chosen edges turns out to be weak. `shrink.py` uses the intersection over $`m`$. Redo these implications every time lower bounds improve. In particular, declaring a contact rules out a simultaneous flip across it.

### Marked comparisons

Each row below uses the marked-member argument of Section 16 and checks **all** 190 pairs and 1,140 triples after expanding the compressed factors. The condition in column three is the existence of at least one entry in that orbit at or below the mark. Except for B42 and C20, whose penalty coefficient is $`1/20000`$, the lower bound is for $`E-\|g-\tau\|^2/5000`$, rounded down. To improve the mark, `checktight.py` first removes the conditional charge, then lower bounds the surviving nonnegative polynomial on subintervals of width $`.001`$ by Chebyshev coefficients. This gives the last column. The geometry is never assumed symmetric.

| Witness | Domain code | Mark | Conditional bound | Every entry exceeds |
|---|---:|---|---:|---:|
| W25 | full original hull | 25 at .500 | 150.890720708 | .535 |
| W21 | original hull with 25 at least .500 | 21 at .500 | 150.882354338 | .504 |
| T24 | −1 | 24 at .460 | 150.888151051 | .502 |
| V23 | −9 | 23 at .490 | 150.885345912 | .520 |
| V22 | −5 | 22 at .435 | 150.882570896 | .452 |
| Z23 | −11 | 23 at .560 | 150.882333998 | .567 |
| Z24 | −11 | 24 at .550 | 150.888073567 | .580 |
| Z25 | −11 | 25 at .585 | 150.893060586 | .613 |
| A22 | −16 | 22 at .500 | 150.883634255 | .525 |
| B42 | −21 | 20 at .425 | 150.881682421 | .432 |
| C20 | −22 | 20 at .450 | 150.881910995 | .466 |

Code −1 uses the first two improved bounds. Code −9 adds $`.502`$ on 24. Code −5 uses $`.502`$ on 24 and $`.497`$ on 23. Code −11 uses $`.502,.520,.452`$ on 24,23,22. Code −16 uses $`.580,.560,.585,.452`$ on 24,23,25,22. All use the first two bounds unless improved. Code −21 uses $`.580,.567,.613,.525`$ on 24,23,25,22 and $`.504`$ on 21. Code −22 adds $`.425`$ on 20 to code −21. The first nine inequalities force 45 nominal contacts above $`.500`$. B42 forces the remaining six above $`.432`$. This is where the nonedge intervals change again, since the six are mandatory contacts and none can flip. On the tightened box C20 forces all six above $`.466`$. These six pairs are

```math
(0,13),(3,4),(4,9),(4,11),(8,13),(13,18).
```

### Entry into the local uniqueness region

All six products are now above $`.466`$. Use A45 on domain −19. The required lower bounds on orbits 20 through 25 are $`.450,.504,.500,.560,.580,.585`$. They are implied by this hypothesis and the preceding table. The checked inequality gives

```math
E-\tfrac{3}{10000}\|g-\tau\|^2\ge150.881533082532498892,\qquad
 \|\tau-g(P)\|<10^{-9}.
```

Hence $`\|g-g(P)\|<.342791`$. The alignment calculation then bounds every product error by $`.200`$, including the rounding allowance on the centers. The previously checked R8c estimate in that box gives radius $`.005658`$, where the local theorem applies. This comparison permits extra contacts, deleted diagonals and flips.

For the alignment step apply the identities of Section 3 with $`P`$ in place of $`X`$. Direct rational elimination gives $`P^TP\succ 6.64 I`$. Starting with $`D\le3\delta^2/6.64`$, iterate the upper bound $`D\le\delta^2/(6.64-D/2)`$ five times. Each pair product changes by at most $`\|d_i\|+\|d_j\|\le\sqrt{2D}`$. Including the $`10^{-11}`$ allowance between the product centers and the normalized table, the stated $`.200`$ band follows. The checker of R8c establishes the bound for every tuple in this band with the hull intervals. The local estimate and $`E(Y)\le E(X)`$ force $`d_*(Y)=0`$.

## 19. Stronger geometry for the last comparisons

The next bounds will be used for rows 34744 and 47496. We retain the notation of Section 13, so $`b=.778`$, $`B=.765`$ bounds the mean of two products at one vertex, and $`a=.425`$ is the contact threshold.

### Empty caps

`cap805.json` treats an arbitrary direction as a zero-charge 21st label. Under the hypothesis that all its products are at most $`h=.805`$, `cap_proof.py` gives $`E>150.882072619`$. It uses the one-pole identity with no marked ordinary class, angular order 11 at the auxiliary pole and 16 at the real labels, and degree-32 tensor checks. The two triple counts are 190 and 1,140. For the multiplier evaluated outside $`[-1,b]`$, the error cost uses the absolute Chebyshev coefficients times the basis values at the extended right endpoint. The uniform allowance is $`700\cdot10^{-9}`$ per triple.

Thus for every direction $`n`$, $`\max_i n\cdot x_i>h`$. A hull edge has both endpoints in a common supporting plane, so $`t>2h^2-1=.29605=l`$. If its product is $`s`$ and $`P=(1+s)/2`$, the opposite product is at least $`2w(P)^2/P-1`$, where

```math
w(P)=\max\{(l+a)/2,\ h^2-\sqrt{(P-h^2)(1-h^2)}\}.
```

This follows from projecting each third vertex and the common-edge midpoint to the supporting normal, as in the opposite pair bound. The first term uses the matching condition. This estimate may be intersected with the bounds obtained from common neighbors in Section 15.

### The two marked-pair bands

For $`-.05\le t\le-.025`$ a pair has a common $`.425`$ contact. For $`-.04\le t\le.025`$ it has a common $`.435`$ contact. The two bands overlap. Together with the $`.425`$ result of Section 6, every product in $`[-.05,.56]`$ requires a common $`.425`$ contact.

`run.py` checks the marked and unmarked parts at the same rational endpoints. The marked-root argument in Sections 3 to 5 of the 18-point proof is used here with two marked roots, their opening force, zero common neighbors, 18 third points, 1,140 triples, angular order 13, 13 force coefficients and 16 positive Legendre orders. The dyadic denominator is $`2^{52}`$. The matrices are checked by rational elimination. The marked polynomial is interpolated with nonnegative weights proportional to the distances to the opposite endpoints, common to the entire sum. For the zero-common case at least one of the two products to every third label is below the threshold. Symmetry allows the first to be bounded by that threshold on each marked triple separately.

`polynomial.py` clears the three cubed chords and rounds the resulting unmarked polynomial at scale $`2^{50}`$. The reduction by two bits from the earlier checker keeps the integer norm small. Each input has degree 55 in each variable and its integer coefficient 1-norm is below $`2^{75}`$. At most 71 dyadic shifts increase this norm by at most $`2\cdot56^4`$ each, including the compensation for rounding and discarded terms. Even the product with $`\binom{55}{27}`$ fits a signed 128-bit integer. The ordering, determinant and marked-tensor arguments are otherwise unchanged from the prior proof.

### From a missing contact to its four sides

Use the notation of the weighted crossing estimates. For missing $`UZ`$ of product $`u`$ crossing $`XY`$, write $`y`$ for the chord combination of $`U,Z`$, $`z=ky`$ for that of $`X,Y`$, with $`k\ge1`$. Their weights have the form $`(1\pm A)/2,(1\pm C)/2`$. Put $`p=(1+u)/2,\ s=|A|,\ c=|C|,\ r=p+(1-p)s^2=\|y\|^2,\ P=(1+a)/2`$.

The endpoint of greater weight in $`y`$ gives $`p+(1-p)s\le B+(b-B)c\le b`$, so $`s<1/4`$. The endpoint of greater weight in $`z`$ has product with $`y`$ at most $`e=B+(b-B)s`$. As in the weighted estimates, this gives

```math
c\le \frac{ke-k^2r}{1-ke}\le \frac{e-r}{1-e},\qquad
 r\le P+(1-P)c^2 .
```

The middle fraction decreases for $`1\le k\le1/\sqrt p`$ since the numerator of its derivative $`e-2kr+ek^2r`$ is already negative at 1 and decreases. The last inequality uses $`X\cdot Y<a`$.

The weight $`\rho`$ of $`X`$ in $`z`$ is at least $`(1-c)/2`$. From $`Z\cdot z\ge p-(1-p)s`$ obtain the first bound below. From $`(U+Z)\cdot z=2kp`$, $`(U+Z)\cdot Y\le2B`$ and $`U\cdot X\le b`$ obtain the second.

```math
Z\cdot X\ge \max\left\{b-\frac{b-p+(1-p)s}{\rho},\
                      2B-b-\frac{2(B-p)}{\rho}\right\}.
```

The same calculation applies to every side. The crossed edge has product at least $`2(r-c^2)/(1-c^2)-1`$. `geometry.py` partitions $`s\in[0,1/4]`$ into 2,500 intervals. For a lower threshold on $`u`$ it uses the smallest $`p,r`$, largest $`e`$, resulting upper bound for $`c`$ and smallest allowed $`\rho`$. Every interval is infeasible at $`u=.445`$ or larger.

| Missing product at least | Each side above | Crossed edge above |
|---:|---:|---:|
| .425 | .4901 | .3946 |
| .430 | .5052 | .4028 |
| .435 | .5339 | .4108 |
| .440 | .5696 | .4186 |
| .442 | .5888 | .4216 |
| .443 | .6014 | .4231 |
| .444 | .6214 | .4246 |

### No common hull neighbor

Suppose $`U,V`$ have no common hull neighbor but $`U\cdot V\ge-.040`$. The previous .025 ceiling and the .435 band force a common $`.435`$ contact $`Z`$. Suppose $`UZ`$ is absent from the hull. Let $`u=U\cdot Z,\ v=V\cdot Z`$ and let $`X,Y`$ be the endpoints of the hull edge crossed by $`UZ`$. At $`Z`$ the direction of $`U`$ is strictly inside the sector $`XZY`$, and the direction of $`V`$ is outside it. Otherwise both missing contacts would be opposite the same hull edge from the same side. Name $`X`$ the first boundary ray on the shorter path from $`U`$ to $`V`$. Neither $`VX`$ nor $`VY`$ is a hull edge. Write $`x=X\cdot Z,\ q=V\cdot X`$.

The two angles at $`Z`$ through $`X`$ have cosines at most

```math
c_1=\frac{b-ux}{\sqrt{(1-u^2)(1-x^2)}},\qquad
 c_2=\frac{q-vx}{\sqrt{(1-v^2)(1-x^2)}}.
```

Use the cosine addition rule to bound $`U\cdot V`$ by $`uv+\sqrt{(1-u^2)(1-v^2)}\cos(\arccos c_1+\arccos c_2)`$, with clipping and impossible cases handled as in Section 13.

The improvement comes from coupling $`q`$ and $`x`$. For $`v\le.445`$ use $`x>.5339`$ and $`q<.445`$. If $`v>.445`$, then $`VZ`$ is a hull edge. When $`q>u`$, the absent contact $`VX`$ has the common hull neighbor $`Z`$. Its crossed edge already supplies two common hull neighbors. There cannot be a third by the $`.365`$ upper bound of Section 13, since $`q\ge.435`$. Thus $`XZ`$ is a side of the crossing of $`VX`$ as well. In both orders, $`x`$ satisfies the side bound for a missing product of at least $`\max(u,q)`$.

`geometry.py` partitions $`\max(u,q)`$ in $`[.435,.445]`$ into widths .0002. The lower endpoint gives a floor for $`x`$, and the upper endpoint bounds $`u,q`$ in the cosine formulas. Within each rational box the cosine upper bounds attain their maxima at corners because the derivative in one variable has the sign of a positive multiple of that variable minus the other one. Directed integer square roots and bisection finish the comparison in 585 boxes, giving $`U\cdot V<-.040`$. Then the two-ray distance argument with $`h=.805`$ applies twice. At a root with every neighbor below $`m`$ against the target, enlarge the two incident spoke products to sum $`2B`$. For $`t<m<0`$, $`(m-tu)/\sqrt{(1-t^2)(1-u^2)}`$ increases with $`u`$. After enlargement $`u\ge 2B-b`$, so the expression decreases in $`t\ge T`$ when $`mT<2B-b`$. The same support angle comparison on 130 intervals excludes $`(T,m)=(-.428,-.040),(-.805,-.428)`$.

## 20. Three strict exclusions and the conclusion

### Hull 48736

Use the original edge bounds $`[.273608,.778]`$, the common-neighbor and opposite-pair comparisons of Section 13 and the earlier distance restrictions of that section. Apply Section 16 with zero penalty. The degree-ten certificate `octa/Ashort.xz` uses the support polynomial with $`h=.798`$ and the first row of the signed inequality of Section 17. This gives

```math
E\ge150.883431334061779539>U.
```

This inequality uses the whole hull domain. No choice among possible contact sets is required.

### Refining the other two domains

1. On the previous universal bounds, apply the initial interval checker to the two files in edge3. Each record with edge $`i`$, endpoint $`j`$ and cut $`r`$ proves the whole box obtained by setting endpoint $`j`$ to $`r`$. Endpoint 1 is the upper endpoint. Discard precisely that side, and tighten endpoint $`1-j`$ instead. Transfer the implication to every image under automorphisms preserving the prior bounds. These calculations fix 35 contacts on 34744 and 28 on 47496.
2. Now use $`h=.805`$ in the support-plane test and the stronger cap and nonedge bounds. In addition to impossible support boxes and boxes with two weak edges, the face tables can skip a cube when its smallest coordinate has upper endpoint at most $`.29605`$ or the two largest lower endpoints sum to more than $`1.53`$. The latter are two products at one vertex, so the two-neighbor bound applies. A cube discarded this way covers no admissible configuration. The interval constructor uses the same $`h`$ for the opposite lower bound and also intersects the new distance caps. All edge lower bounds are at least $`.29605`$.
3. `cuts.py` checks more single-box exclusions on **arbitrary pairs**. A record is a pair index, endpoint selector, signed little-endian 16-bit boundary and a 952-entry signed little-endian integer vector. All pairs are indexed in lexicographic order on the graph6 row. Edges retain the original bin numbers. Nonedge endpoints are in units of $`1/4096`$ and use closed intervals. The initial upper grid index 1823 rounds $`.445`$ outward. Again, one inequality removes one side and every permissible image of that side. The symmetry test now requires preservation of both the edge and the nonedge intervals. A nonedge exactly on the cut is covered. These records force 39 contacts on 34744 and 36 on 47496. The two files are `iter34744.bin` and `iter47496.bin`. Their replay is sufficient for the unconditioned higher-order calculation on 47496.

The edges are indexed by their position among the 54 edges for the preliminary cuts. The subsequent records use the full list of 190 pairs. A symmetry can transfer a cut only if it preserves both the preceding edge ranges and all current nonedge bounds. No two actual products are equated.

### Two degree-ten comparisons

For each of the last two hulls, take the intersections of the preceding intervals. Verify that every certified pair interval contains the interval just obtained. Use the stronger support polynomial with $`h=.805`$ on each of the 36 faces. In the signed polynomial of Section 17 choose the row for $`L=.490`$ or $`.420`$ when both other sides have the requisite lower bounds, otherwise use $`.296`$. The same squared polynomial in the shared edge coordinate weights both contributions. The new support term in `chamber/checked.py` adds the exact difference between the two support polynomials to the existing multiplier.

| Source row | Initial cuts | Additional cuts | Energy lower bound |
|---:|---:|---:|---:|
| 34744 | 23 | 151 | 150.881602558688757091 |
| 47496 | 10 | 79 | 150.881675011624216669 |

Neither certificate uses a penalty or a remaining marked-member condition. Both bounds exceed $`U`$. They apply to the particular restricted domains and give no asserted separation in energy from configurations close to the reference.

### Conclusion

Take an arbitrary global minimizer. The cap theorem places the origin in the interior of its hull. Triangulate every polygonal face without adding vertices. Sections 7 through 11 show that the resulting triangulation occurs in the census. This argument allows flat faces. Sections 12 through 14 leave just six keys. Section 15 rules out two, and this section rules out three more. By Section 18 the remaining key forces equality with the configuration of Section 2 after an orthogonal transformation and relabelling. Existence of a minimizer now proves both global optimality and uniqueness. $`\square`$

## 21. Verification and provenance

The top-level command `bash check.sh` checks the stored witnesses. The optional command `bash check.sh --compact` regenerates the first three streams of integer factors. Both routes require every inequality and all coverage comparisons. A failure to generate a suitable vector stops the compact route. Neither a stopping tolerance nor a numerical optimizer's status certifies an inequality.

| Section | Main verification files | Result |
|---|---|---|
| 2, 3 | `local/check.py` | Root, symmetry, local comparison |
| 4, 5 | `outer/check.sh` | Separation and contact graph |
| 6 | `gap/replay.sh` | Common contacts |
| 7, 8 | `reductions/replay.sh` | Covering and crossing |
| 9 | `valence/replay.sh` | Degree at most seven |
| 10 | `stars7/count.sh` | At most five exceptional degrees |
| 11 | `leaner/census.sh`, `cap/split.py` | Exhaustive partition |
| 12 | `cap/early.sh` | First 13,668 hulls |
| 13 | `polar/replay.sh` | Pair intervals |
| 14 | `faces/replay.sh`, `trees/replay.sh` | Six surviving hulls |
| 15 | `rankend/replay.sh` | Two exclusions |
| 16, 17 | `hullbridge/check16.py`, `chamber/sharp.py` | Labelled polynomial bounds |
| 18 | `tight/base.sh`, `tight/replay.sh` | Reference uniqueness |
| 19 | `force/core.sh` | Improved geometry |
| 20 | `fan/check.py`, `move/replay.sh`, `chamber/checked.py` | Final three exclusions |

The auxiliary audit reconstructs the graph keys by a separate encoding. It checks the integer volumes of the subdivided bin boxes and both orders of the intersections in Section 15. For the last three hulls it recomputes all automorphisms by induced-subgraph search and all 570 pair intervals. It uses every subset of common neighbors in the Cauchy bound. It assumes the individual cut and leaf comparisons verified by the main calculation.

The reductions build on the proofs of the Thomson problem for 15, 16 and 18 points by Lukas Liehr. The marked-root identities, contraction construction and labelled harmonic inequalities in particular use the earlier proofs. The repository's `SOURCES.md` gives the revisions, links and scope of each adaptation. The construction and the numerical identification of the candidate use no assumption that a published table of energies is optimal.
