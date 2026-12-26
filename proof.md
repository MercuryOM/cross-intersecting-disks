# Four points suffice for one colour of cross-intersecting disks

**MercuryOM** · Research manuscript · Computer-assisted proof

**Abstract.** Suppose that every red disk meets every blue disk in two finite families of closed Euclidean disks. We prove that four points pierce one whole colour, and that three do not always suffice. The radii can vary independently. A simultaneous normalization on the sphere gives two small supporting caps of one colour. When the resulting constraints do not immediately give a four-point transversal of the other colour, we try four prescribed sites on the first colour. A single cap missed by that test supplies a constraint on every cap of the other colour. We reduce the remaining continuous problem to two finite tables of integer data. A separate family of 19 disks certifies sharpness.

**Theorem.** Write $D(c,r)=\{x\in\mathbb R^2:\|x-c\|\le r\}$ for $r\ge0$. For a finite family $\mathcal F$ of such disks let $\tau(\mathcal F)$ be the minimum size of a point set meeting every member, with $\tau(\varnothing)=0$. Then

$$
\bigl(\forall R\in\mathcal R\ \forall B\in\mathcal B,\ R\cap B\ne\varnothing\bigr)
\quad\Longrightarrow\quad \min\{\tau(\mathcal R),\tau(\mathcal B)\}\le4.
$$

The constant is sharp even for positive radii. Repetitions, containment and tangencies are allowed. No intersection is required within a colour. A common set of sites must work for an entire colour. A point of intersection in the hypothesis may depend on the pair.

**Context.** We take the word “circles” in Conjecture 7.1 of Gomez-Navarro and Roldán-Pensado [1] in the filled-disk sense, in view of the convex-body setting and the connection there to Danzer's theorem [2]. Degenerate disks are an explicit extension. The distinction matters. Take 18 unit *circumferences* with centres $(i/20,0)$ for $1\le i\le18$, the first nine red and the rest blue. Every pair crosses, but a fixed point $(x,y)$ satisfies $(x-t)^2+y^2=1$ for at most two values of $t$. Four points miss at least one circumference of each colour.

The diagonal case $\mathcal R=\mathcal B$ already supplies the classical lower bound. In the other direction, the hypothesis gives no pairwise intersection theorem directly applicable to either family. For two families of positive-radius disks, Theorem 4.3 of [1] gives a dichotomy. One family can be pierced by four points, or a single line meets every member of the union. A line transversal alone gives no bound on the number of points along it needed to meet arbitrary disks. We prove the four-point conclusion even when that line exists.

The role of the second colour is most visible in §4. The text uses the geometric route of the [revised Chinese manuscript](proof.zh.md). The [proof comparison](comparison.md) describes the parallel Lean proof and its different choices. The two tables and the coordinate list are part of the proof.

## 1. A common sphere and supports of one colour

An empty family is already pierced. A disk of radius zero supplies a point piercing the other colour. We may suppose all radii are positive and neither colour has a common point.

### 1.1. Normalization

Choose $o\in\mathbb R^2$ and $\sigma>0$. For $u=(x-o)/\sigma$ use the map and inverse

$$
 n=\frac{(2u_1,2u_2,\|u\|^2-1)}{1+\|u\|^2},
 \qquad x=o+\sigma\frac{(n_1,n_2)}{1-n_3}.
$$

These give a bijection with the unit sphere minus its north pole. Put $p=c-o$. Substitution converts membership in $D(c,r)$ to

$$
 L\cdot n\ge H,\qquad
 L=(2\sigma p,\|p\|^2-r^2-\sigma^2),\quad H=\|p\|^2+\sigma^2-r^2.
$$

Since $\|L\|^2=H^2+4r^2\sigma^2$, the image is the spherical cap with unit centre $L/\|L\|$ and angular radius $b\in(0,\pi)$ given by $\cot b=H/(2r\sigma)$. At the north pole the left side falls short by $2\sigma^2$. Thus no original cap contains it, even when the cap is larger than a hemisphere.

Minimize the largest cotangent over both colours together. Equivalently, maximize the smallest angular radius $a$. For any initially feasible bound $K$ on the cotangents, the sublevel conditions are

$$
 \|o-c\|^2+(\sigma-rK)^2\le r^2(1+K^2)
$$

for every disk. Intersect these closed balls with $\sigma\ge0$. This gives a nonempty compact set. At height zero the inequalities would place $o$ in every disk. The whole set therefore has positive height, and the optimum is attained.

Write $a_*=\arccos(1/3)$. If $a\ge a_*$, the four vertices of a regular tetrahedron inscribed in the sphere work for both colours. For instance, take the sign vectors of product $+1$ divided by $\sqrt3$. Each face has equation $v\cdot x=-1/3$ for the opposite vertex $v$. The tetrahedron contains the ball of radius $1/3$ about zero. Its support value in any unit direction is at least $1/3$, so some vertex hits the cap in that direction. Henceforth $a<a_*$.

Call a cap active if its radius equals $a$. The gradient of its cotangent in $(o,\sigma)$ equals $-L/(2r\sigma^2)$. If zero were outside the convex hull of the active centres, the point $z$ of this hull closest to zero would satisfy $z\cdot v\ge\|z\|^2>0$ for each active centre $v$, by minimizing along the segment from $z$ to $v$. A short step in direction $z$ would lower every active cotangent. The other finitely many cotangents stay below the old maximum by continuity. This contradicts optimality.

Thus there are active unit vectors $v_i$ with positive weights $w_i$ summing to one and $\sum_i w_iv_i=0$, using at most four terms. Indeed if there are more, the vectors $(v_i,1)$ are dependent. Vary the weights along a nonzero dependence until a weight first vanishes, delete it and repeat.

### 1.2. The support pair

**Lemma.** There are two active caps of one colour whose centres have angle $2d$ with

$$
 0\le d\le90^\circ,\qquad
 \cos^2 d\le k:=\max\{1/3,-\cos(2a)\}. \tag{1}
$$

**Proof.** Some two terms of the balance have inner product at most $-1/3$. Otherwise the squared norm of the sum would be strictly greater than $(4\sum_i w_i^2-1)/3\ge0$. If all terms have one colour we are done. Put $d_0=\arccos(1/\sqrt3)$. When $a<d_0$, opposite colours have angular distance at most $2a<2d_0$ because the caps meet. The selected pair then has the same colour.

Now $d_0\le a<a_*$, so $k=-\cos(2a)\in[1/3,7/9)$. Normalize the weights within each of the two nonempty colours and write $U,V$ for the resulting means. They are oppositely directed or both zero. Every cross inner product is at least $-k$, whence $\|U\|\|V\|=-U\cdot V\le k$. With two terms of each colour, the norm of each mean is at least the cosine of its half-angle, since the midpoint is closest to zero on that chord. The smaller norm is at most $\sqrt{k}$.

If one colour has one term, its mean has norm one. The other mean has norm at most $k<1$ and uses two or three terms. Let $2d$ be the largest angle within this group. Expanding its squared norm and using the sum of squared normalized weights at least $1/3$ gives

$$
 k^2\ge 1-\tfrac43\sin^2 d,\qquad
 \sin^2d\ge\tfrac34(1-k^2)\ge1-k.
$$

The last inequality follows from $k\ge1/3$. This proves (1).

Call the supporting colour red, interchanging names if necessary. An orthogonal change of coordinates makes the centres

$$
 U_\pm=(C,0,\pm S),\qquad C=\cos d,\quad S=\sin d.
$$

For an antipodal pair choose any perpendicular horizontal axis. Every blue cap with centre $n$ and radius $b$ has $b\ge a$. If $b<90^\circ$, both intersections imply, by the spherical triangle inequality,

$$
 Cn_x-S|n_z|\ge\cos(a+b). \tag{2}
$$

All blue layouts below have zero in their convex hull. They automatically hit every cap with $b\ge90^\circ$, since some site has nonnegative scalar product with its centre. For rays this condition survives normalization, by multiplying the coefficients of a positive dependence by the corresponding lengths.

## 2. Two ranges covered on the equator

Here angles are expressed in degrees. Fix a blue cap with $b<90^\circ$. Put $h=|n_z|$, $R=\sqrt{1-h^2}$ and let $\delta$ be the distance to the farther support. Then $\delta\le a+b$. In both ranges below $R>0$, since at a pole $\delta=90^\circ+d>90^\circ+a$. Let $\phi\in[0,180^\circ]$ be the absolute longitude and put

$$
 v=C\cos\phi,\qquad \delta_0=\arccos v,\qquad \cos\delta=vR-Sh.
$$

An equatorial point at longitude difference $\theta$ hits exactly when $R\cos\theta\ge\cos b$. Our bounds will give $\cos b/R\le1$, so the allowed longitude half-width is $W=\arccos(\cos b/R)$.

Two observations will be useful. First, if $0\le\delta-\alpha\le b$ and $0\le\alpha\le d$, write $j=h/R$. Then

$$
 \frac{\cos b}{R}\le
 (v-Sj)\cos\alpha+\sin\alpha\sqrt{1+j^2-(v-Sj)^2}. \tag{3}
$$

This is the addition formula for $\cos(\delta-\alpha)/R$. The right side is nonincreasing in $j$. For $C>0$ the radical equals

$$
 \sqrt{(Cj+vS/C)^2+1-v^2/C^2}.
$$

Its increase is at most $C$ times the increase in $j$ by the triangle inequality, while $S\cos\alpha\ge C\sin\alpha$. For $C=0$ the radical is one.

Second, $\delta_0$ is 1-Lipschitz in longitude, being distance from a moving equatorial point to a fixed support. On any gap between consecutive sites, a 1-Lipschitz lower bound for $W$ suffices if its value at the midpoint is at least half the gap. Moving away from that midpoint reduces distance to the nearer endpoint at unit speed. Only the lower-bound function needs to be defined at longitudes where no feasible blue cap exists.

### 2.1. Small radii of the supports

Suppose $a\le45^\circ$. Then $d\ge d_0$ by (1) and $S\ge|v|$. Since $1-R\le h$, we have $\delta\ge\delta_0$. We claim

$$
 W\ge
 \begin{cases}
 \delta_0/2 & \phi\le90^\circ,\\
 \delta_0-45^\circ & \phi\ge90^\circ .
 \end{cases} \tag{4}
$$

If $\delta\le90^\circ$, then $v\ge0$ and $h\le v/\sqrt{S^2+v^2}\le C$. From $b\ge\delta/2$ and $R\le1-h^2/2$ we obtain

$$
 2\cos^2 b\le 1+vR-Sh\le(1+v)(1-h^2).
$$

Indeed $(1+v/2)h\le(1+1/(2\sqrt3))/\sqrt3<\sqrt{2/3}\le S$. Dividing by $2R^2$ gives the first bound.

If $\delta\ge90^\circ$, use (3) with $\alpha=45^\circ$, since $\delta\le a+b$. When $v\ge0$, decrease $j$ to $v/S$, where $\delta=90^\circ$. There the right side of (3) equals the ratio for the auxiliary radius $45^\circ=\delta/2$, already bounded above by $\cos(\delta_0/2)$. When $v\le0$, decrease $j$ to zero, obtaining $\cos(\delta_0-45^\circ)$. A nonpositive upper bound excludes the cap altogether. At $v=0$ both estimates agree. This also justifies the definition of $W$.

Place sites at longitudes $\pm p,\pm q$ with $p=d/2$ and $q=d+45^\circ$. The two symmetric pairs have midpoints on opposite sides of the origin. The continuous piecewise bound in (4) is 1-Lipschitz. At the gap midpoints $0$ and $180^\circ$ it equals $p$ and $180^\circ-q$, respectively. Write $e=90^\circ-d<40^\circ$. The remaining positive midpoint is $90^\circ-3e/4$, with half-gap $45^\circ-e/4$. By (4) it suffices that

$$
 \sin e\sin(3e/4)\le\sin(e/2).
$$

This follows from the double-angle formula and $2\sin(3e/4)<1$, including $e=0$. Reflection deals with the last gap.

### 2.2. Nearly antipodal supports

Suppose $45^\circ\le a\le52^\circ$ and $d\ge80^\circ$. Write $e=90^\circ-d$. Set

$$
 p=45^\circ-e/6,\qquad Q=45^\circ+e/2.
$$

Use $\pm p,\pm(180^\circ-Q)$. Three gaps have length $2p$, and the back gap has length $2Q$. Again the convex hull contains zero. It suffices to show $W\ge p$ everywhere and $W\ge\delta_0/2$ when $v\le0$. Indeed the entire back gap has $v\le0$, and at its midpoint $\delta_0/2=Q$.

First reduce to $\delta\le104^\circ$. If $\delta>104^\circ$, apply (3) with $\alpha=52^\circ$. At $j=0$ the distance is $\delta_0\le100^\circ$. By continuity we can decrease $j$ until the distance is $104^\circ$, increasing the bound in (3) weakly. There it is exactly $\cos(52^\circ)/R$ with the new $R$. Apply the following argument at this new point with auxiliary $b=52^\circ$. The bounds will depend only on $d,\phi$, which have stayed fixed.

For $\delta\le104^\circ$ we use only $b\ge\max(45^\circ,\delta/2)$. Since $\cos\delta\le CR-Sh=\cos(d+\arcsin h)$ we have $h\le\sin24^\circ<0.42$. Also $C<0.175$ and $S>0.98$. Put

$$
 J=\frac{2\cos^2 b}{R^2}\le\frac{1+vR-Sh}{R^2}.
$$

If $v\le0$, then $h^2-Sh+vR(1-R)\le0$, so $J\le1+v$. This yields $W\ge\delta_0/2\ge45^\circ$.

If $v>0$ and $h\le C$, use $b\ge45^\circ$ to get $J\le1/S^2$. For $v>0$ and $h>C$, we have $R<S$ and $vR-Sh\le-S(h-C)$. Since $S^3>0.98^3>0.42+0.175>h+C$,

$$
 S^2(1+vR-Sh)\le S^2-S^3(h-C)\le S^2-(h+C)(h-C)=R^2.
$$

Again $J\le1/S^2$. As $3C\le S^2$ and $\sin e\le3\sin(e/3)$,

$$
 1/S^2=1+C^2/S^2\le1+C/3\le1+\sin(e/3)=2\cos^2 p.
$$

This proves the width bounds, including existence of $W$.

**A second choice of sites.** The same estimates also explain the different front pair in Lean. Put $p'=\tfrac12\arccos(C/3)$. The preceding display already gives $W\ge p'$ and $p\le p'\le45^\circ$. Replacing $p$ by $p'$ increases the front gap to $2p'$ but shortens each adjacent gap to $3p-p'\le2p'$. The back gap is unchanged. Thus both choices work. The formal derivation uses algebraic inequalities directly.

## 3. Partition and direct layouts

Encode $a,d$ by **real** parameters $A=10^4\tan(a/2)$ and $D=10^4\tan(d/2)$. No rounding of the actual angles occurs. For an endpoint $j$ put

$$
 (\operatorname{co}(j),\operatorname{si}(j))=
 \frac{(10^8-j^2,20000j)}{10^8+j^2},\qquad
 \operatorname{ct}(j)=\operatorname{co}(j)/\operatorname{si}(j).
$$

These are the cosine, sine and cotangent of $2\arctan(j/10^4)$. Denote that angle by $\theta_j$. The 77 rows of [direct.txt](direct.txt) cover the two rectangles

$$
 [4142,4770]\times[5176,8391],\qquad
 [5950,7072]\times[2480,10000]
$$

and $[L,R]\times[E,10000]$ for each row of the following table. For $[L,R]\times[D_0,E]$ in the same row use §4. All boundaries are included.

| Band | $L$ | $R$ | $D_0$ | $E$ | Leaves | Excluded | Layouts |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4770 | 4980 | 5176 | 5435 | 31 | 3 | 28 |
| 1 | 4980 | 5200 | 5100 | 5663 | 22 | 4 | 18 |
| 2 | 5200 | 5420 | 4715 | 5892 | 40 | 9 | 31 |
| 3 | 5420 | 5660 | 4315 | 6142 | 69 | 19 | 50 |
| 4 | 5660 | 5820 | 4070 | 6309 | 41 | 13 | 28 |
| 5 | 5820 | 5950 | 3880 | 6445 | 37 | 11 | 26 |

**Why the partition suffices.** The code of $45^\circ$ is $10^4(\sqrt2-1)>4142$. We have $51^\circ<\theta_{4770}<52^\circ$ and $\theta_{8391}>80^\circ$. Also $52^\circ<d_0$ and the code of $d_0$ is $10^4\sqrt{2-\sqrt3}>5176$. Thus when $45^\circ\le a\le\theta_{4770}$, (1) gives $d\ge d_0$ and either the first rectangle or §2.2 applies. The extension through $52^\circ$ matters because stopping at $51^\circ$ would leave a gap.

For each band the rational comparisons

$$
 \operatorname{co}(D_0)^2\ge
 \max\{1/3,\operatorname{si}(R)^2-\operatorname{co}(R)^2\}
$$

imply $D\ge D_0$ by (1) and monotonicity. Finally the code of $a_*$ is $10^4/\sqrt2<7072$, and $\operatorname{co}(2480)^2>7/9$. This proves coverage to the tetrahedral threshold. For the elementary degree comparisons one can use $3.1415926<\pi<3.1415927$, the alternating sine and cosine series at the half-angles through terms of degrees 13 and 14 respectively, and $\tan x\ge x+x^3/3$ at $26^\circ$ in radians. The latter follows by integrating $1+\tan^2 x\ge1+x^2$. The function `constants` in [verify_four.py](verify_four.py) implements the threshold tests with rational bounds from the alternating arctangent series.

**Reading a direct row.** The first four integers are the endpoints for $A,D$, in that order. The next two integers $i,j$ specify angles $p=\theta_i,q=\theta_j$. Use $(-\cos q,\pm\sin q,0)$ together with $(\cos p,\pm\sin p,0)$ for type E or $(\cos p,0,\pm\sin p)$ for type T. Both midpoints lie on the $x$-axis, on opposite sides of zero. To verify the rectangle cover, cut at every first-coordinate endpoint. In each resulting strip merge the second-coordinate intervals of the rows spanning the strip. All the requested intervals are covered, including endpoints. Section 5 verifies these sites for every blue cap in the corresponding rectangle.

## 4. A missed red cap changes the choice of colour

In one of the six remaining bands, try the following four sites for red,

$$
 \mathcal P=\{(3/5,0,\pm4/5),\ (-3/5,\pm4/5,0)\}.
$$

If they hit red, stop. Otherwise fix **one actual red cap** of centre $m$ and radius $c_0$ missed by all four sites. The sites span space and sum to zero, so $\rho=\max_{P\in\mathcal P}P\cdot m>0$. A miss means $\rho<\cos c_0$. Enlarge that cap concentrically to radius $c=\arccos\rho$. We have $a\le c_0<c<90^\circ$, and every blue cap meets the enlarged cap.

Reflect the entire configuration in the $y$ and $z$ coordinates as necessary to make $m_y,m_z\ge0$. These changes preserve both the support pair and the trial sites as sets. Then $X=m/\rho=(x,y,z)$ satisfies

$$
 \|X\|=\sec c>\sec a,\quad 3x+4z\le5,\quad -3x+4y\le5,\quad y,z\ge0.
$$

At least one of the two upper bounds is tight. Since $-5/3\le x\le5/3$, put $x=5(2u-1)/3$, $Y_0=5u/2$, $Z_0=5(1-u)/2$. The bounds read $y\le Y_0$ and $z\le Z_0$. For $u,w\in[0,1]$ we have one of the following representations,

$$
 \begin{array}{lll}
 \text{face a}&X=(x,Y_0,wZ_0),&P=(-3/5,4/5,0),\\
 \text{face b}&X=(x,wY_0,Z_0),&P=(3/5,0,4/5).
 \end{array} \tag{5}
$$

Either face is allowed on the common edge. If the factor multiplying $w$ vanishes, take $w=0$. On each face the indicated unit site is fixed and $X\cdot P=1$. Consequently

$$
 \tan c=\sqrt{\|X\|^2-1}=\|X-P\|. \tag{6}
$$

**Corner lemma.** In a closed subbox for $A,D,u,w$ on a fixed face, let $X_i$ be the four corner values in the last two coordinates. Since (5) is affine in each variable separately, $X$ is a convex combination of these values. If every $\|X_i\|<\sec a_l$, where $a_l$ corresponds to the lower end of $A$, the triangle inequality excludes the box by $\|X\|>\sec a\ge\sec a_l$.

Otherwise consider any blue cap of centre $n$ and radius $b<90^\circ$. Put $s=\cot b$, $Y=n/\sin b$, so $\|Y\|^2=1+s^2$. From $m\cdot n\ge\cos(c+b)$, divide by $\cos c\sin b>0$ and use (6) to get

$$
 s\le X\cdot Y+\|X-P\|.
$$

For this fixed $P$ the right side is convex in $X$. Thus at least one corner satisfies

$$
 -X_i\cdot Y\le\|X_i-P\|-s. \tag{7}
$$

The anchor $P$ is essential to this convexity argument. The formula $\sqrt{\|X\|^2-1}$ alone would not justify it.

**Reading the face table.** Each line of [faces.txt](faces.txt) starts with a band number and a face letter. Start with the band's $A,D$ intervals and two copies of $[0,1024]$ for $1024u,1024w$. For each subsequent path digit $j=0,\ldots,7$, split coordinate $\lfloor j/2\rfloor$ (numbered from zero) at the floor of the average of its integer endpoints. An even digit keeps the lower closed half, an odd digit the upper closed half. The split point belongs to both. Recursively checking that every internal node has both children along the same coordinate and that every line is consumed once proves coverage of the twelve roots.

There are 240 leaves. The 59 bare paths pass the exclusion test above. Each of the other 181 paths is followed by four nonzero integer triples. Normalize them separately for the blue sites. Section 5 checks the **same four sites** against every one of the four possible corner inequalities separately.

For example the first path `0a4460460` gives $A\in[4770,4822]$, $D\in[5176,5435]$, $u\in[0,128/1024]$, $w\in[0,256/1024]$. Its first ray is $(42066044,58555475,-69294331)$. At $u=0,w=0$ we have $X_i=(-5/3,0,0)$ and $\|X_i-P\|=4/3$. The extra row is $5Y_x/3\le4/3-s$. In particular the coefficient of $s$ is negative.

**Order of choices.** The supports are fixed first. If the red trial fails, choose the missed red cap, the reflections, face and leaf once. The four blue sites are now fixed. The corner in (7) can vary with the blue cap, as can the endpoint selected below. Neither choice changes the sites. We use just the successful set for one colour.

## 5. From finitely many rows to whole continuous boxes

Let $[a_l,a_r]$ and $[d_l,d_r]$ be the ranges in a row, decoded as angles. For each face layout the four alternating signed minors obtained by omitting one ray at a time all have the same strict sign. Cofactor expansion gives a positive linear dependence and rank three. The direct layouts have the convex hull property by symmetry. This handles large blue caps as explained after (2).

### 5.1. Necessary conditions for a miss

For a missed blue cap with $b<90^\circ$, use the variables $Y,s$ of §4. For every site ray $v$ we have $v\cdot Y<\|v\|s$ and $0<s\le\cot a_l$. From (2),

$$
 -Y_x\cos d+|Y_z|\sin d\le\sin a-s\cos a\le\sin a_r-s\cos a_r .
$$

The second inequality uses monotonicity for $s\ge0$. The left side is concave in $t=\cos d$, since $\sin d=\sqrt{1-t^2}$. Its value is at least the smaller endpoint value. For **one common endpoint** $d'\in\{d_l,d_r\}$ we therefore have both inequalities

$$
 -Y_x\cos d'\ \pm Y_z\sin d'\le\sin a_r-s\cos a_r . \tag{8}
$$

Each system consists of the four site inequalities, these two rows and, for a face, one row (7). Relax the site inequalities to weak inequalities and allow $0\le s\le\cot a_l$. Round the site lengths and the norm in (7) upwards. This can only enlarge the feasible region.

For integer rays use $\lfloor\sqrt{\|v\|^2-1}\rfloor+1$. In (5), with $H_0=1024$ and $M=6H_0^2$, each corner has integer $I=MX_i$. Use the upper bound

$$
 \frac{\lfloor\sqrt{10^{12}(\|I\|^2-M^2)}\rfloor+1}{10^6 M}
$$

for $\|X_i-P\|$. For an angle use the rational pair in §3. Positive denominators can now be cleared, leaving only integer rows $a_i\cdot Y\le b_i+c_i s$ and rational bounds on $s$.

### 5.2. A finite vertex test

At fixed $s$ these rows give a bounded polyhedron. Indeed a recession direction has nonpositive dot products with the rays, hence all zero by positive dependence. In type T and on the faces the rays span space. In type E they span the horizontal plane, and the opposite signs in (8) force the remaining component to vanish since $\sin d'>0$. For completeness, unbounded feasible points would give a nonzero recession direction by taking a convergent subsequence after normalization.

If the polyhedron is nonempty, a maximizer of $\|Y\|^2$ exists. Its tight normals must span space. Otherwise a small movement in both directions perpendicular to all tight normals preserves feasibility by finite slack, and one direction strictly increases the squared norm. Thus it suffices to check triples of independent tight normals, including degenerate vertices with more than three tight rows.

For each such triple, Cramer's rule gives $Y=(F+sG)/H$ with integer vectors $F,G$ and a positive integer $H$, after correcting the common sign. Each row clips the initial interval by

$$
 (a_i\cdot G-Hc_i)s\le Hb_i-a_i\cdot F.
$$

Skip empty intervals and keep singletons. On each remaining interval require

$$
 (\|G\|^2-H^2)s^2+2(F\cdot G)s+\|F\|^2-H^2<0. \tag{9}
$$

Test both endpoints and also the stationary point when the quadratic is strictly concave and that point is in the interval. The leading coefficient need not have a prescribed sign. All comparisons reduce to integer arithmetic with positive denominators. Success forces $\|Y\|^2<1+s^2$ throughout the feasible region, contradicting the exact norm identity for a cap.

### 5.3. The finite calculation and conclusion

The following is sufficient to implement the finite test independently.

```text
Check the thresholds, strip cover and face trees of Sections 3 and 4.
For each direct row or nonexcluded face leaf:
    Check the rays and their positive dependence.
    For each support endpoint and each applicable corner (one empty choice for direct):
        Form the six or seven relaxed rows.
        For each triple with nonzero determinant:
            Solve the three equalities and clip the cotangent interval by every row.
            On a nonempty interval check (9), including any interior maximum.
```

| Input | Layouts | Systems with distinct corners per leaf | Nonempty triple intervals |
|---|---:|---:|---:|
| Direct | 77 | 154 | 1,938 |
| Face | 181 | 1,412 | 25,829 |

All tests pass using [verify_four.py](verify_four.py). The counts in the last column count triples with multiplicity. The separate [tangent check](cross_check.py) uses $t=\tan b$, $Z=n/\cos b$, a different rounding and an unbounded last interval. With repeated corners it treats $181\cdot4\cdot2=1448$ face systems. The [reproduction guide](REPRODUCE.md) also gives a four-dimensional check. The [formal proof](comparison.md) uses a three-step motion and a bilinear test in place of enumerating all stationary points.

We have exhausted the parameter ranges. Undo all orthogonal changes of coordinates. Discard a site at the north pole if present, since no original cap contains it. Apply the inverse map in §1 to the remaining sites. They pierce the selected colour with at most four points. This completes the upper bound.

## 6. Sharpness with integer disks

Any pairwise-intersecting family requiring four points can be used twice, once in each colour. This explains the classical lower bound from [1, Theorem 1.2] and [2]. Here is an independent verification for a specific positive-radius example. The geometric inspiration is the construction of Har-Peled et al. [3, §5]. We make no assertion that 19 is minimal or that the lower-bound idea is new.

### 6.1. Input and forbidden triples

Use the 19 lines of [lower.txt](lower.txt) in order, starting at 1. Each line consists of the two integer coordinates of $c_i$ and the positive integer $r_i$. These integers define the disks exactly. Call $1,11,\ldots,19$ the inner group and $2,\ldots,10$ the outer group. The names indicate only a partition. For all 171 pairs direct comparison gives

$$
 (r_i-r_j)^2<\|c_i-c_j\|^2<(r_i+r_j)^2.
$$

The minimum slack on the right is $2985215578405439$. Thus distinct disks have crossing boundaries. Equal-index copies in different colours meet as well.

For any three disks and positive weights $w_i$, put $H=\sum_i w_i$ and $\bar c=\sum_i w_i c_i/H$. Expanding squares gives

$$
 H\sum_i w_i(\|x-c_i\|^2-r_i^2)=H^2\|x-\bar c\|^2+\Delta,
$$

$$
 \Delta=\sum_{i<j}w_iw_j\|c_i-c_j\|^2-H\sum_i w_ir_i^2 .
$$

If $\Delta>0$, the triple has empty intersection. For every line of [weights.tsv](logs/weights.tsv), read the three disk numbers, three positive weights and reported $\Delta$. Recompute the expression and require strict positivity. How the weights were found is immaterial. The [generator and check](lower_weights.py) supply the following finite facts.

1. The first 360 triples consist of one inner disk and two outer disks in all possible ways. Hence a point meeting an inner disk hits at most one outer disk.
2. The next nine triples are $(1,j,j+9)$ for $2\le j\le10$. Hence a point meeting every inner disk hits no outer disk.
3. The last 33 triples use only outer disks. Enumerate the 512 subsets of the nine outer indices. Discard each subset containing any of the 33 triples. Of the 133 survivors the largest has size five, and the largest union of two has size eight. One may verify this simply by looping over all ordered pairs of survivors. Every single-point hit set on the outer disks survives. The converse is unnecessary.

If only one of three points meets the inner group, that point must meet all of it, leaving the other two to hit nine outer disks, which is impossible. If at least two meet the inner group, at most $1+1+5=7$ outer disks are hit. With no inner hits, failure is immediate. Fewer than three points cannot do better. Copying the family gives the required two-colour obstruction.

### 6.2. Four explicit points and a separate enumeration

For indices $i<j$ let $(a,b)=c_j-c_i$, $L=a^2+b^2$, $t=L+r_i^2-r_j^2$ and $d=4Lr_i^2-t^2$. The two boundary intersections are

$$
 P_{ij}^{\pm}=c_i+\frac{t(a,b)\pm\sqrt d\,(-b,a)}{2L}.
$$

The following four choices hit every disk. The signs refer to this formula and all indices are one-based.

| Point | Disks hit |
|---|---|
| $P_{5,8}^{+}$ | 3, 4, 5, 8 |
| $P_{2,8}^{+}$ | 2, 6, 7, 8 |
| $P_{2,5}^{+}$ | 2, 5, 9, 10 |
| $P_{1,11}^{+}$ | 1 and 11 through 19 |

Membership reduces to the sign of $A+B\sqrt d$ for integers $A,B$. If the two summands have opposite signs compare $A^2$ with $B^2d$, allowing equality. See [arrangement.py](audit/arrangement.py) for the point labels and tests.

For a second lower-bound argument, any nonempty subfamily hit by one point can be hit at one of the 342 pairwise boundary intersections, possibly gaining additional hits. A singleton is immediate. Otherwise move along a ray to the boundary of the common intersection. If just one disk is tight, move along its boundary toward a point outside another disk of the subfamily, which exists by strict crossing. At the first exit from the common intersection, closedness retains every hit and a second disk becomes tight.

The [boundary enumeration](lower.py) gives 200 distinct hit sets, of which 28 are maximal under inclusion. Checking their $\binom{30}{3}=4060$ unordered triples with repetition gives maximum union size 18. As a check on the candidate reduction, one can instead maximize the first coordinate on the intersection. With just one tight disk the extremum must be its rightmost point. Adding these 19 candidates gives 202 distinct hit sets and the same 28 maximal ones. Thus the coordinate example itself has piercing number exactly four.

## References and scope

1. C. Gomez-Navarro and E. Roldán-Pensado, [Transversals to Colorful Intersecting Convex Sets](https://doi.org/10.1007/s00454-024-00669-3), *Discrete & Computational Geometry*, Theorem 1.2 and Conjecture 7.1. See also the [page containing the conjecture](https://d-nb.info/134232336X/34#page=17).
2. L. Danzer, Zur Lösung des Gallaischen Problems über Kreisscheiben in der euklidischen Ebene, *Studia Sci. Math. Hung.* **21** (1986), 111–134. Bibliographic data and the historical attribution follow [1].
3. S. Har-Peled et al., [arXiv:1801.03158](https://arxiv.org/abs/1801.03158), §5. Source of the geometric idea for the lower example.

AI tools were used extensively in the research, proof development, programming, formalization, checking and drafting. The manuscript has not undergone external peer review. The formal result concerns closed disks and sharpness. It does not certify historical attribution, priority or a line-by-line transcription of the exposition.
