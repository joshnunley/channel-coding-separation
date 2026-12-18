# Comparing finite channels by uniform message tests

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, Lean formalization, computations and writing. Section 18 describes the contributions. Author review and independent human verification are pending.

**Abstract.** Suppose two channels have the same optimal probability of transmitting a uniform message in one use, for every message count. Giving one of four messages double weight can already separate their success probabilities, $3/5$ versus $1/2$. We determine the worst asymptotic loss for general priors. When the receiver predicts a correlated variable, we give a finite channel with a sharp logarithmic loss against its class of competitors. A separate bound compares adaptive networks with noiseless links weighted by uniform success probabilities. We prove the optimal leading constant for this benchmark with one call.

## 1. Three scales of loss

A sender sees a letter and has one use of a finite channel. A receiver sees only the output. Both may choose their maps freely. Suppose a channel comes with the following record. For each positive integer $k$, it gives the largest probability of correctly delivering one of $k$ equally likely messages.

How far apart can channels with identical records be? Compare the larger optimized success probability with the smaller on a new task. Throughout the paper $\ln$ is the natural logarithm. The first two rows concern worst ratios. The interval bounds the coefficient in the second row. The last row fixes the numerator channel.

| Task | Budget $N$ | Ratio to leading order |
|---|---|---|
| Exact delivery under a new prior | Messages | $\ln N/\ln\ln N$ |
| Correlated prediction | Channel width | $[0.2820,0.5+o(1)]\cdot\ln N$ |
| Prediction with subset reports | Input letters | $\ln N/(2\sqrt{\pi})$ |

Width is the smaller alphabet size of the channel in the numerator. In the third row this channel always reports a set containing its input. Its other properties, including an exact square-root performance record, follow from a product of binary laws.

A different comparison replaces one or more calls with noiseless links. With one call the worst ratio to the resulting benchmark is asymptotic to $\tfrac12\ln N$. The distinction between these two logarithmic comparisons is central to the results.

<!-- page -->

## 2. Four messages and seven nodes

Start with the leaves $0,1,2,3$ of a binary tree. The two parents collect even and odd leaves. Use two channels in opposite directions.

* $W$ takes a leaf. It returns the root with probability $1/2$, the leaf's parent with probability $1/4$ and the leaf itself with probability $1/4$.
* $V$ takes any node. Its output is a leaf, with the following probability **per leaf**.

| Input node | Descendant leaf | Other leaf |
|---|---|---|
| Root | $1/4$ | None |
| Parent | $3/8$ | $1/8$ |
| Leaf | $1/2$ | $1/6$ |

### An upper bound one can check by eye

Multiply the success probability on $k$ uniform labels by $k$. For either channel the result is a sum over outputs. Each output contributes the entry in the row used for the label the decoder picks.

Assign prices of $1/2$ to the root, $1/4$ to each parent and zero to leaves for $W$. For $V$ assign $1/4$ to each leaf. The prices sum to one in each case. In any row the total positive excess over the prices is at most $1/4$. Thus any choice of $k$ rows scores at most $1+k/4$. Both channels also have column maxima summing to two. One label always scores one.

| Labels | Rows for $W$ | Rows for $V$ | Best score |
|---|---|---|---|
| 1 | Any | Any | $1$ |
| 2 | 0 and 1 | Both parents | $3/2$ |
| 3 | 0, 1 and 2 | Even parent, 1 and 3 | $7/4$ |
| 4 or more | All leaves | All leaves | $2$ |

Choose a maximizing label in each output column. Extra labels can be ignored. The table proves equality at every size.

### Doubling one mass

Now give the letters weights $(2,1,1,1)/5$. For $W$ the equal parts contribute at most $2/5$. The bonus for letter zero contributes at most $1/5$. Both are attained by sending the named leaf and favoring zero on ties.

For $V$ multiply through by five. At output $z$ the score is at most $1/2+(2V(u,z)-1/2)_+$, where $u$ encodes zero and $t_+=\max(t,0)$. In each row the excess sums to at most $1/2$. Naming leaves gives equality. The two optima are $3/5$ and $1/2$.

<!-- page -->

## 3. Tests, predictions and ratios

Let $W:X\to Y$ be a row-stochastic matrix. Alphabets are finite and nonempty. For a nonnegative $X$ by $Y$ matrix $T$ set
$$
 A_T(k)=\max_{e:[k]\to X}\sum_{y\in Y}\max_{i\in[k]}T(e(i),y).
$$
Choices may repeat. For $W$ a decoder can attain every inner maximum at once, so $A_W(k)/k$ is exactly the optimal uniform success probability. Call $A_W$ its profile. Write $W\preceq V$ when $A_W(k)\le A_V(k)$ at all positive integers $k$.

The sender observes $a\in A$ and the receiver predicts $d\in D$. Write $F(d,a)$ for their joint mass. The optimal success probability is
$$
 P_W(F)=\max_{e:A\to X,\,g:Y\to D}\sum_{a,y} W(e(a),y) F(g(y),a).
$$
Random coins independent of the experiment may be fixed by averaging. The same formula covers any nonnegative reward multiplied by the observation probability. A common normalization converts every nonzero reward table into a prediction problem with the same ratio. Exact delivery corresponds to a diagonal table. A constant guess gives positive success for every probability law.

### Theorem 1. Correlated prediction

Let $H(N)$ be the supremum of $P_W(F)/P_V(F)$ over $W\preceq V$, joint laws and $W$ of width at most $N$. Impose profile equality to obtain $H_=(N)$. For $\ln N\ge8$,
$$
 \frac{\tfrac12\ln N-2}{\sqrt{\pi}}-1
 \ \le\ H_=(N)\ \le\ H(N)\ \le\ 2+\tfrac12\ln N .
$$

For the particular channel $W_N$ of Section 4, fix $W=W_N$ and vary $F,V$ as above. The two corresponding suprema, with or without profile equality, both lie between the same lower bound and
$$
                  \frac{\tfrac12\ln N+2}{\sqrt{\pi}}+1.
$$
Their common leading coefficient is $1/(2\sqrt{\pi})$. For unrestricted pairs the sharp coefficient remains open. Sections 4–7 prove the fixed-channel assertion. Sections 11–12 give the general upper bound.

<!-- page -->

## 4. A channel that reports a subset

For each input $x\in[N]$, an output $S\subseteq[N]$ containing $x$ receives probability $m_{|S|}$. All other outputs receive probability zero. Put $m_0=0$ and compute the remaining entries in increasing order from
$$
 m_s=\sqrt N-\sqrt{N-s}-\sum_{j=0}^{s-1}\binom{s}{j}m_j .
 \tag{1}
$$
For example, when $N=2$, the input is revealed by a singleton with probability $\sqrt2-1$. The full set is returned with probability $2-\sqrt2$. All entries in (1) are finite expressions in radicals. The subtraction makes direct numerical evaluation sensitive to cancellation.

### Why the entries are probabilities

For $t>0$, let $\mu_t$ be the product law including each of the $N$ letters independently with probability $p_t=1-e^{-t^2}$. For a nonempty set $S$ define
$$
 M(S)=\frac1{\sqrt{\pi}}\int_0^\infty
       p_t^{|S|}(1-p_t)^{N-|S|}\frac{dt}{t^2}.
$$
Set $M(\varnothing)=0$. The integrand for a nonempty set is bounded by $\min(1,t^2)/t^2$. If a codebook uses $a$ distinct letters, the probability under $\mu_t$ of hitting one of them is $1-e^{-at^2}$. The total $M$-mass of sets hitting the codebook is therefore $\sqrt a$, by
$$
 \int_0^\infty\frac{1-e^{-at^2}}{t^2}\,dt
       =2a\int_0^\infty e^{-at^2}\,dt=\sqrt{\pi a}\quad(a>0).
$$
Integration by parts has zero boundary terms since $(1-e^{-at^2})/t$ tends to zero at both ends. At $a=0$ the original integral vanishes.

The mass of lists contained in an $s$-set equals the total mass $\sqrt N$ minus the mass hitting its complement. Grouping by size gives (1), hence $M(S)=m_{|S|}$. A one-letter codebook proves row normalization. On a hit the decoder can select any matching label. Thus
$$
             A_{W_N}(k)=\sqrt{\min(k,N)}.
$$
The integral constructs a finite matrix. The channel has no continuous input or output.

<!-- page -->

## 5. A competitor with the same profile

Take a finite reference probability space with partitions into $j$ cells of equal mass for each $1\le j\le N$. Residues of a uniform integer in $[0,N!)$ modulo $j$ suffice. Alternatively divide the unit interval into $j$ equal parts for every $j$ and take the common refinement, weighting each atom by length. This uses at most $1+N(N-1)/2$ atoms, by counting internal endpoints.

An input $c$ of $V_N$ chooses one cell of one partition. Write $u=\sqrt j$. Relative to the reference law the output density is
$$
 D_c(z)=\begin{cases}u & z\in c,\\ u/(1+u)& z\notin c.\end{cases}
$$
Its mean is one. Choosing all $j$ cells gives score $\sqrt j$. The pointwise density cap $\sqrt N$ handles $k\ge N$.

For the remaining upper bound fix $v>0$. In every row,
$$
                    \mathbb E(D_c-v/2)_+\le 1/(2v).
$$
If the smaller density is at least $v/2$, this is $1-v/2\le1/(2v)$. Otherwise only the chosen cell can contribute, and $(u-v/2)_+/u^2\le1/(2v)$ by $(u-v)^2\ge0$. The maximum of $k$ densities is at most $v/2$ plus their summed excesses. Choose $v=\sqrt k$. This proves profile equality for every $k$.

### The distinguishing reward

For $S\ne\varnothing$ pay $F(S,x)=(\sqrt{N/|S|}-1)\mathbf1_{\{x\in S\}}$, and set the empty reward to zero. Use counting measure on inputs. For an arbitrary $V_N$ encoder and decoder put $H=u\mathbf1_{\{z\in c\}}$ for the cell encoding $x$ and $R=F(S(z),x)$. Then
$$
                      2D_c(z)R\le H^2+R^2+2R.
$$
Indeed $D_c\le1+H$. At fixed $x$, $\mathbb E_z H^2=1$. At fixed $z$, $\sum_x(R^2+2R)\le N$. Hence every competing strategy scores at most $N$.

<!-- page -->

## 6. How much can any prediction task gain?

Define a single finite quantity
$$
 G_N=\sum_{s=1}^N\binom Ns m_s\sqrt{s/N}.
$$
On $W_N$ send $x$ and report the received list. The reward of Section 5 then gives $N(G_N-1)$, since $\sum_S |S|M(S)=N$ by row normalization. This proves a ratio of at least $G_N-1$ whenever that lower bound is positive. Divide the table by its total mass to obtain a joint probability law.

### A converse using all relabelings

Let $V$ be any channel with $W_N\preceq V$. Fix an arbitrary nonnegative table and optimal strategy on $W_N$. For input $x$ and output $S$, add the rewards of all observations mapped to $x$, using the receiver's decision at $S$. Call the resulting matrix $F(S,x)$. The chosen score is $\sum_{x,S}W_N(x,S)F(S,x)$. Any strategy on $V$ for this matrix composes with the two fixed maps to give a strategy on the original task. Write $P$ for the latter optimum on $V$.

Average $F$ over all simultaneous permutations of the letters in $x$ and $S$. The direct score is unchanged by symmetry of $M$. Every competing score remains at most $P$, since a permutation can be absorbed at the two ends. On $x\in S$ the averaged reward now has a common value $c_s$ depending only on $s=|S|$. Indeed any bijection between two equal-size sets carrying one marked member to the other extends to the complements.

For $s\ge1$ use $k=\lceil N/s\rceil$ blocks of at most $s$ letters. Pad each to size $s$. Send the block index with an optimal uniform code on $V$, predicting the padded list on decoding. A common random cyclic shift and its inverse make each index correct with probability at least $1/\sqrt k$. Some fixed shift attains the average. Thus
$$
 N c_s\le\sqrt k\,P\le(\sqrt{N/s}+1)P .
$$
Multiply by $sM(S)/N$ and sum over lists. The direct score is at most $(G_N+1)P$. The interval $[G_N-1,G_N+1]$ has constant length even as the number of possible outputs grows exponentially.

<!-- page -->

## 7. The logarithm from the middle scales

Let $U=|S|/N$ under a product law with inclusion probability $p$. Put $b_N(p)=\mathbb E\sqrt U$. The finite sum in Section 6 satisfies
$$
                  \sqrt\pi\,G_N=\int_0^\infty b_N(p_t)\,\frac{dt}{t^2}.
$$
The empty set contributes zero. The identity follows by interchanging a finite sum and the integrals defining $M$.

### A bound uniform in the inclusion probability

Summing one- and two-letter inclusion probabilities gives $\mathbb E U=p$ and $\mathbb E(p-U)^2=p(1-p)/N$. For every $0\le p\le1$,
$$
         \sqrt p-\frac1{\sqrt N}\le b_N(p)\le\min(\sqrt p,\sqrt N\,p).
$$
The upper bounds follow from concavity and $\sqrt j\le j$ for integers $j\ge0$. For $p>0$, use $\sqrt p(\sqrt p-\sqrt U)\le |p-U|$ and Cauchy–Schwarz. The zero case is immediate.

### Integrating the bounds

Write $a=N^{-1/2}$. Since $p_t\le\min(t^2,1)$, the integrand is at most $\sqrt N$ on $(0,a]$, $1/t$ on $(a,1]$ and $1/t^2$ above one. The two tails contribute at most one each.

For the reverse bound, $e^{t^2}\ge1+t^2$ gives $\sqrt{p_t}\ge t/(1+t)\ge t-t^2$. On the middle interval alone we obtain
$$
 \int_a^1 \left(\frac1t-1-\frac{a}{t^2}\right)\,dt
        \ge \ln(1/a)-2 .
$$
Consequently $|\sqrt\pi\,G_N-\tfrac12\ln N|\le2$. For $\ln N\ge8$ the lower ratio in Theorem 1 is positive. This proves the fixed-channel assertion for every sufficiently large integer size.

For orientation, at $N=64,256,512$, formula (1) gives $G_N$ approximately $2.1124,2.5017,2.6968$. The script checks the coefficients of all subset-hit identities through ten letters as integers before computing larger examples with additional precision.

<!-- page -->

## 8. Exact transmission with arbitrary priors

**Theorem 2.** Restrict to diagonal laws with at most $N$ messages. Denote the two worst ratios for profile equality and dominance by $D_=(N)$ and $D(N)$. Then
$$
                  D_=(N)\sim D(N)\sim\frac{\ln N}{\ln\ln N}.
$$
The proof exploits the fact that a wrong decision on a message earns zero. A single optimal code on $V$ can be reused to control many different groups of messages on $W$.

### Replacing the preceding group

Take integers $M\ge2,d\ge0$ with $N\le\sum_{i=0}^d M^i$. Pad the probabilities with zeros, sort in descending order and make consecutive groups $G_i$ of size $M^i$. Padding preserves both optima. Extend the old encoders arbitrarily, and when passing back to the original task reassign decisions for zero-weight dummy messages to a real message.

Fix an optimal code on $V$ with value $P$. Let $B_i$ be its contribution from $G_i$. For a code on $W$ the first group contributes at most $P$, since a constant guess can deliver the most likely message. For $i\ge1$ let $c_i$ be the largest mass in $G_i$. Restricting the encoder to this group and reassigning decisions outside it bounds its contribution by
$$
                 c_i A_W(M^i)\le c_i A_V(M^i).
$$

Choose an optimal uniform code on $V$ at size $M^i$. Split its labels into $M$ bins of size $M^{i-1}$. For each bin try the following change. Re-encode the preceding group $G_{i-1}$ by bijecting it to that bin and using the uniform encoder there. If the uniform decoder picks a label in the bin, return the corresponding message in $G_{i-1}$. Else keep the old decision.

Summed over the $M$ trials, each output invokes the new rule once. Its new message has mass at least $c_i$. Each old correct contribution outside the preceding group survives in the other $M-1$ trials. By optimality,
$$
 c_i A_V(M^i)+(M-1)(P-B_{i-1})\le MP .
$$
Thus group $i$ costs at most $P+(M-1)B_{i-1}$. Sum using $\sum_i B_i=P$ to get $D(N)\le d+M$.

<!-- page -->

## 9. Reveal or hide the resolution

To find channels with the same record, first choose an integer base $M\ge2$, a depth $d\ge1$ and a real $1<r<M$. Write
$$
 K_i=M^i,\quad L=M^d,\quad q_i=(r/M)^i,\quad
 Q=\sum_{i=0}^d q_i.
$$
Both channels draw a resolution $i$ with probability $q_i/Q$. We want their optimized profiles to be the same sum of elementary functions
$$
             A(k)=\frac1Q\sum_{i=0}^d q_i\min(k,K_i).
 \tag{2}
$$

### The first channel labels its output

Given $x\in\{0,\dots,L-1\}$, report $(i,x\bmod K_i)$. At resolution $i$ any list of $k$ inputs reaches at most $\min(k,K_i)$ residues. Consecutive integers reduced modulo $L$ reach that many at every resolution, because each $K_i$ divides $L$. The decoder may choose any label giving the observed residue at the reported resolution. This realizes (2).

### The second channel conceals the resolution

Use the equal-cell partitions of Section 5 with sizes $1,\dots,L$. Inputs are cells. On choosing a cell from the partition into $j$ parts, put $b=\min(j,K_i)$ and use output density
$$
 D_i=\begin{cases}
 b &\text{on the chosen cell},\\
 (j-b)/(j-1)&\text{outside it}.
 \end{cases}
$$
At $j=1$ use density one. Each row has unit mass. For fixed $i$ the row bound gives score at most $k$, and the density cap gives $K_i$. Their minimum bounds every code.

For a given $k$, choose all cells in the partition of size $j=\min(k,L)$ and decode by membership. Ignore extra labels. The score at each resolution is exactly $\min(k,K_i)$ for this *same* encoder and decoder, which do not see $i$. Linearity of a fixed strategy's score gives (2).

This construction works for any mixing probabilities. The geometric choice will let the first channel deliver messages of quite different weights at the same time.

<!-- page -->

## 10. Charging the two ranges of resolutions

For message $0\le x<L$, let $j(x)$ be the first $j$ with $x<K_j$. Give $x$ weight $p_x=r^{-j(x)}$. Divide by $\sum_x p_x$ for the actual prior. In this calculation scale both success probabilities by $Q\sum_x p_x$.

**Revealed resolution.** Send $x$ and decode the residue as its least representative. At resolution $i$ each $x<K_i$ is delivered, with weight at least $r^{-i}$. This contributes at least $q_i K_i r^{-i}=1$. The total is at least $d+1$.

**Hidden resolution.** At an output decoded to $x$, put $j=j(x)$. For $i\le j$ bound the weighted density by
$$
 r^{-j}\sum_{i=0}^j q_i K_i=r^{-j}\sum_{i=0}^j r^i\le\frac{r}{r-1}.
$$
This bound integrates once over the common output space. For $i>j$ use the full probability mass of each row. The remaining cost per message is at most
$$
 r^{-j}\sum_{i>j} q_i\le \frac1{K_j}\frac{r}{M-r}.
$$
At most $K_j$ messages have first index $j$. Consequently
$$
        D_=(L)\ge \frac{d+1}{r/(r-1)+(d+1)r/(M-r)}.
 \tag{3}
$$

### Choosing parameters

Put $t=\ln N$ and $w=\ln t$. In Section 8 take $M=\lceil t/w^2\rceil$ and $d=\lceil t/\ln M\rceil$. Here $\ln M\sim w$, $d\sim t/w$ and $M=o(t/w)$. In (3) take $M=\lceil t\rceil$, $d=\lfloor t/\ln M\rfloor$ and $r=\sqrt w$. Then $L\le N$, $d\sim t/w$ and the denominator tends to one. This proves Theorem 2.

For an explicit version, whenever $a\ge4$ and $w\ge a^4$, Lean proves
$$
 (1-4/a)t/w\le D_=(N)\le D(N)\le(1+5/a)t/w.
$$
Use $r=a$ for this version. The finite bounds in Sections 8 and 10 are more informative at small sizes.

<!-- page -->

## 11. A paired greedy inequality

For nonnegative matrices $W:X\to Y$ and $F:Y\to X$ write $\langle W,F\rangle=\sum_{x,y} W(x,y)F(y,x)$. Let $N=\min(|X|,|Y|)$ and put
$$
 C_N=2\sum_{i=1}^N(\sqrt i-\sqrt{i-1})^2,\qquad
 B_*=\max_{1\le k\le N}\frac{A_W(k)A_F(k)}k .
$$

**Lemma 3.** We have $\langle W,F\rangle\le C_N B_*$, with $C_N\le 2+\tfrac12\ln N$. The inequality still holds when both profiles in $B_*$ are replaced by their greedy scores.

### Removing residuals

In each matrix separately start with zero column maxima. At each step choose the row giving the largest increase in their sum. Subtract the running maxima from their respective columns and take positive parts to form a residual. Before step $i$, the largest row sums of the two residuals are the next gains $a_i$ and $b_i$. They decrease weakly.

Pair the two residuals. Updating the first can decrease any entry in column $y$ by at most the increase in that column's maximum. The corresponding row $y$ of the other residual has sum at most $b_i$. The total loss is therefore at most $a_i b_i$. Updating the other matrix costs at most the same again. After $N$ steps one residual vanishes, since a selected row can never contribute another positive gain.

### A square-root envelope

Put $z_i=\sqrt{a_i b_i}$ and $z_{N+1}=0$. Cauchy–Schwarz gives $\sum_{i\le j} z_i\le\sqrt{jB_*}$ from the two greedy scores at $j$. Multiply by $z_j-z_{j+1}$ and sum by parts. With $\delta_i=\sqrt i-\sqrt{i-1}$,
$$
 \sum_i z_i^2\le\sqrt{B_*}\sum_i z_i\delta_i
        \le\sqrt{B_*}\left(\sum_i z_i^2\sum_i\delta_i^2\right)^{1/2}.
$$
This bounds the accumulated loss $2\sum_i z_i^2$. For $i>1$ apply $\ln u\ge 2(u-1)/(u+1)$ at $u=\sqrt{i/(i-1)}$ to get $4\delta_i^2\le\ln(i/(i-1))$. Summation proves the numerical estimate.

<!-- page -->

## 12. From a code to a comparison of channels

Assume $W\preceq V$. Fix an optimal strategy on $W$ for a prediction table $F$. Combine observations and decisions as in Section 6 to obtain $G:Y\to X$. The strategy earns $\langle W,G\rangle$.

For any $1\le k\le N$ choose $k$ rows of $G$ and, for each input $x$, select one of the $k$ indices maximizing the entry in column $x$. Optimize the rows. This gives $A_G(k)$ over a noiseless link with $k$ labels.

### Removing the uniformity assumption

The selected indices can be arbitrarily far from uniformly distributed. Use a code for $V$ attaining $A_V(k)$ and add a common random shift modulo $k$ before encoding. Subtract it after decoding. Each intended index is recovered with probability $A_V(k)/k$. Other outcomes have nonnegative reward. Some fixed shift attains at least the mean, so
$$
 P_V(F)\ge\max_{1\le k\le N}\frac{A_G(k)A_V(k)}{k}
          \ge\frac{\langle W,G\rangle}{C_N}.
$$
The last step uses Lemma 3 and the profile hypothesis. This completes Theorem 1.

### One comparison for all tasks

Let $U$ range over the matrices obtained by placing deterministic maps before and after $V$, with the input and output alphabets of $W$. Some convex mixture $\bar U$ satisfies
$$
                     W(x,y)\le C_N\bar U(x,y)\quad\text{for every }x,y.
 \tag{4}
$$
Otherwise the compact convex hull of the $C_N U$ misses the closed convex set of matrices entrywise above $W$. Strict separation gives a functional bounded below there and strictly smaller on the hull. Its coefficients must be nonnegative, since each entry can grow arbitrarily. Taking those coefficients as rewards contradicts the preceding comparison for direct use of $W$.

At factor one, equality of the row sums forces exact simulation. For larger factors (4) gives a multiplicative guarantee on nonnegative rewards. The proof uses finite-dimensional separation. The logarithmic estimate enters only in bounding the support function of the convex hull.

<!-- page -->

## 13. A noiseless benchmark for scheduled calls

A finite team has a common nonnegative terminal reward. A state $\omega$ with a known law determines private signals, one for each participant, and specifies the reward as a function of the terminal actions. Fix a finite linearly ordered set of point-to-point calls. At call $i$ a designated sender chooses $x_i\in X_i$ using its signal and earlier letters received. Given the state, history and input, the receiver gets $y_i\in Y_i$ with probability $W_i(x_i,y_i)$. Terminal actions use each participant's signal and all its received letters.

The task is unchanged when a link is replaced. In particular the reward uses terminal actions, with no direct dependence on a raw wire symbol. A participant can remember its own earlier deterministic decisions, since these can be reconstructed from its information. Private observations may be correlated through the state.

Write $P$ for optimal expected reward. Let $P_0(k)$ be the optimum if call $i$ instead carries a noiseless label among $k_i$ possibilities. For widths $N_i=\min(|X_i|,|Y_i|)$ define
$$
      B=\max_{1\le k_i\le N_i}
         P_0(k)\prod_i\frac{A_{W_i}(k_i)}{k_i}.
 \tag{5}
$$
The factors give credit for uniform messages regardless of the distribution of noiseless labels. A particular code can earn more than its credit.

**Theorem 4.** Every such task satisfies
$$
                    B\le P\le B\prod_i C_{N_i}.
$$
More generally, for two families of calls $W_i,V_i$, suppose every nonnegative test matrix $G$ on the ends of call $i$ satisfies
$$
                  \langle W_i,G\rangle\le r_i P_{V_i}(G)
$$
with $r_i\ge0$. Then $P_W\le P_V\prod_i r_i$ for this entire team. In particular $W_i\preceq V_i$ suffices with $r_i=C_{N_i}$, even with different alphabets.

In Section 2 the noiseless values are $2/5,3/5,4/5,1$. Multiplying by the respective uniform probabilities gives $B=1/2$ for $W$, while $P=3/5$. The four-label identity code with an optimal uniform decoder favoring zero on ties earns $3/5$ on the given prior. The gap in (5) measures the loss in guaranteed credit. A concatenated code may attain the noisy optimum.

<!-- page -->

## 14. Why the factors multiply

For a fixed policy write $b=(b_i)_i$ for a transcript and $x_i(\omega,b)$ for the input at call $i$. This input depends only on the sender's local information before $i$. Let $w(\omega,b)$ be the state probability times the terminal reward. The expected value is the nonnegative tensor contraction
$$
           \sum_{\omega,b} w(\omega,b)
                       \prod_i W_i(x_i(\omega,b),b_i).
 \tag{6}
$$
The product is a probability law on transcripts at each state. Sum out the last call. Earlier factors and the last input are constant on that fiber, and the last row sums to one. Iterate backwards.

### Replacing a call

Holding the other kernels fixed, (6) is $\langle W_i,G\rangle$ with $G\ge0$, by grouping histories according to input and output at $i$. A better score on another channel for this matrix is implementable locally. The sender applies a map before the call and the receiver transforms the received symbol before using it anywhere. Summing the raw histories that give each transformed history proves the equality of scores. No participant gains access to a new signal.

Apply the test inequality in Theorem 4 one call at a time, updating the other factors and the policy each time. The product bound follows. For the upper bound in (5), Lemma 3 gives some $k_i$ and a noiseless strategy at that call, with cost $C_{N_i} A_{W_i}(k_i)/k_i$. Retain each choice while processing the remaining calls. This produces an admissible tuple in (5).

For the lower bound start with its optimizing noiseless strategy. At one call the cyclic shift argument of Section 12 turns a noiseless label into an actual transmission retaining at least the uniform credit. Iterate over calls. The formal proof embeds the labels into both original alphabets, with left inverses on the images. It checks that compressing to the labels and lifting back preserve the optimized benchmark.

For positive values the logarithmic loss is at most $\sum_i\ln C_{N_i}$. With a bounded number of calls and $\ln N_i=O(n)$ the loss divided by $n$ tends to zero. Treating a block as a single call requires that its inputs be fixed before its outputs are observed.

<!-- page -->

## 15. Sharp loss for the credited benchmark

**Theorem 5.** For one sender and one receiver, let $R(N)$ be the supremum of $P/B$ for one call of width at most $N$, nonnegative payoffs and $B>0$. For $n=\ln N\ge128$,
$$
                n/2-3\ln n-8\le R(N)\le n/2+2.
$$
In particular $R(N)/\ln N\to1/2$. Theorem 4 gives the upper bound. The lower example uses a binary payoff and many independent scales of sparse incidence.

The same supremum results if we restrict to the reward tables of Section 3, as in `SingleLimit`. Group an optimal one-call policy into $G$ as in Section 14. Composing local strategies gives $P_W(G)=P$ and $P_0(k)\ge A_G(k)$. The table has the same numerator and a positive, possibly smaller, denominator. Conversely any table is a team task with no receiver signal.

### Finite graphs with controlled neighborhoods

Set $\epsilon=h=1/n$ and $L=\lceil n(n-6\ln n-10)/2\rceil$. For $0\le j<L$ put
$$
 x_j=\sqrt{4n}\,e^{jh},\quad K_j=x_j^2,\quad
 m_j=\lceil100 n^4 K_j\rceil .
$$
The height $n-6\ln n-10$ is positive. Summing the geometric progression using $e^{2/n}-1\ge2/n$ gives $\sum m_j\le202 n^6 e^{2L/n}\le e^n$.

For each block suppress $j$. We need a bipartite graph on $m$ vertices per side with edge density at least $(1-\epsilon)/K$, in which any $k$ vertices on either side touch at most
$$
                  (1+\epsilon)m(1-e^{-k/K})
 \tag{7}
$$
opposite vertices. Include edges independently with probability $1-e^{-1/K}\ge1/(K+1)\ge(1-\epsilon/2)/K$.

For a fixed nonempty set the neighborhood size is binomial with mean $\mu=m(1-e^{-k/K})$. Exponential Markov at $\ln(1+\epsilon)$ bounds a failure probability by $e^{-b\mu}$ with $b=(1+\epsilon)\ln(1+\epsilon)-\epsilon\ge\epsilon^2/3$. When failure is possible, $e^{-k/K}>\epsilon/(1+\epsilon)$, so $\mu\ge m(k/K)\epsilon/(1+\epsilon)$.

Write $z=e^{-b\epsilon m/((1+\epsilon)K)}\le e^{-16n}$. The expected failure count on both sides is at most $2((1+z)^m-1)\le4mz$, since $mz\le e^{-15n}$. Thus $8mzK<\epsilon$. Subtract the failure count from edge density. The expectation exceeds $(1-\epsilon)/K$, forcing an outcome with no failure and sufficient density.

<!-- page -->

## 16. Pricing a list across the blocks

Make a block diagonal matrix $T$. In block $j$ put $x_j/m_j$ on edges and zero elsewhere. Each row and column has mass at most $(1+\epsilon)/x_j\le1$ by (7). Add a single erasure output to complete each row to a probability distribution, giving $W$ of width at most $N$.

The sender sees a row, with prior proportional to $x_j/m_j$ in block $j$. The sender transmits to a receiver who wins by naming a neighboring column. The action $\bot$ pays zero. Our direct decoder reports $\bot$ on erasure, though other decoders may guess a column. Omit the common normalization $\sum_j x_j$ in all scores. Sending the row and naming the received column gives
$$
                         \sum_{u,v} T(u,v)^2\ge L(1-\epsilon).
$$

### One price for both directions

For a list of $k$ rows, let $k_j$ count choices in block $j$. By the two-sided neighborhood bound, each of $A_T(k)$ and $A_{T^\top}(k)$ is at most the maximum over allocations of
$$
                   (1+\epsilon)\sum_j x_j(1-e^{-k_j/x_j^2}).
$$
For $x,\lambda>0$ maximize $x(1-e^{-t/x^2})-\lambda t$ over $t\ge0$. The maximum is $x f(\lambda x)$, with $f(u)=1-u+u\ln u$ on $(0,1)$ and zero above. This decreasing function integrates to $1/4$. On $[e^{-h}x_j,x_j]$ it satisfies $f(\lambda x)\ge f(\lambda x_j)$. These intervals have disjoint interiors. Therefore
$$
 \sum_j x_j(1-e^{-k_j/x_j^2})
 \le\lambda k+\frac{1}{4\lambda(1-e^{-h})}\le\sqrt{(n+1)k}
$$
at $\lambda=\sqrt{n+1}/(2\sqrt k)$, since $1-e^{-1/n}\ge1/(n+1)$.

Both profiles are bounded by $b\sqrt k$ for $b=(1+1/n)\sqrt{n+1}$. The optimal noiseless reward is $A_{T^\top}(k)$, also at most $k$ by the column bound. Since $A_W(k)\le1+A_T(k)$, bound the erasure term using $A_{T^\top}(k)\le k$ and the other term using the two square-root bounds. The credited value is at most $1+b^2\le n+5$. It is positive by any successful edge. Divide the direct score by $n+5$ and substitute $L$ to obtain Theorem 5.

<!-- page -->

## 17. Relation to channel orders and coding

### Which comparison is being made?

[Shannon (1958)](https://doi.org/10.1016/S0019-9958(58)90239-0) introduced an inclusion order for discrete memoryless channels. A simulation uses random pairs of local maps. [Nasser, Theorem 2](https://arxiv.org/pdf/1705.01394#page=8) characterizes that order by games, including tests with positive normalized payoffs. [Raginsky](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf) studies approximate comparison via Shannon deficiency. Our tests retain only the optimized uniform success probabilities for a single use. Equation (4) converts that restricted information to a multiplicative bound.

The quantifier over encoders matters. [Buscemi, Corollary 1](https://arxiv.org/pdf/1803.02945#page=3) gives a uniform-prior criterion for degradability on a common input alphabet. It compares optimal decoders **for every shared stochastic encoder**. Here each channel chooses its own best encoder. Profile equality is compatible with the losses in Sections 2–10. We make no assertion of equality of coding performance for every block length.

### Related tools

The hit representation in Section 4 also follows from [Strokorb and Schlather, Corollary 16 and Remark 17](https://arxiv.org/pdf/1504.03459#page=13) and [Corollary 20](https://arxiv.org/pdf/1504.03459#page=16). Apply the Bernstein function $\sqrt{t}$ to the cardinality function. Our integral formula permits the gain calculation in Section 7.

[Barman and Fawzi, Proposition 2.1](https://arxiv.org/pdf/1508.04095#page=3) formulate optimal uniform-message coding as submodular row selection. Lemma 3 couples two such selections through the decrease of a matrix pairing. [Oufkir, Fawzi and Berta, Proposition 2.1](https://arxiv.org/pdf/2410.08140#page=6) give an entrywise guarantee for shared-randomness simulation from a nonsignaling relaxation. [Shkel, Tan and Draper](https://arxiv.org/pdf/1405.0891#page=9) discuss nonuniform messages through unequal protection. Theorem 2 estimates the extremal ratio over pairs of channels given their optimized uniform profiles.

Network equivalence for capacities is developed by [Koetter, Effros and Médard](https://arxiv.org/abs/1007.1033). [Tian, Chen, Diggavi and Shamai](https://arxiv.org/abs/1004.2648) study source-channel separation in lossy networks. [Oufkir, Yao and Berta](https://arxiv.org/abs/2509.15200) analyze strong converse exponents for channel interconversion. Theorems 4–5 concern a finite product of uniform success factors, each attached to a separately chosen noiseless link.

These comparisons explain the scope of the questions. They do not establish priority. In particular it would be useful to compare the paired inequality systematically with other bounds on one-shot simulation.

<!-- page -->

## 18. Verification and methodology

### What to check first

The accompanying Lean 4 sources use the namespace `Separation`. The repository's verification guide gives full names and commands. Each entry below ends in a theorem or a small group of theorems that can be checked from the pinned dependencies.

| Source | Statement to inspect |
|---|---|
| `FourExample` | The two rational matrices, all uniform sizes and all three exact values |
| `RadicalMass` | The entry recurrence and finite formula for $G_N$ |
| `GainBounds` and `ListUpper` | Constant-error bounds on opposite sides of $G_N$ |
| `PredictionLimits` | The limits in Theorem 2 and the fixed-channel part of Theorem 1 |
| `PredictionSup` | The two inequalities for unrestricted prediction |
| `Geometric` and `Order` | Lemma 3, the code comparison and the mixture in (4) |
| `Scheduled` and `TeamTransfer` | Local information, normalized histories, the benchmark and products of comparison factors |
| `SingleLimit` | The finite bounds and limit in Theorem 5 |

The limits refer to suprema of actual optimized scores. The proof checker sees finite types of unrestricted cardinality. In the equal-cell realization it uses residues modulo a factorial. The smaller interval realization, the informal comments on fixing independent random coins and the consequence for asymptotic network rates are explanations in the text. No efficiency claim is made for optimizing protocols or storing the matrices.

### Contributions and review

Joshua Nunley directed the research program and requested formal verification and exposition. OpenAI Codex contributed substantially to the proofs and software. An earlier AI-assisted project draft supplied the exact-delivery argument, a binary-tree example, the paired inequality, network benchmark and multiscale graph construction. During this preparation Codex developed the subset channel, the matching fixed-channel converse, the finite radical computation and additional formal proofs of the operational statements. It also prepared this manuscript and checked the cited comparisons against the sources.

The formalization establishes implications in a specified model. Assessing the model, literature, significance and attribution requires human judgment. Independent human review, author sign-off and peer review remain outstanding. No priority claim is intended.
