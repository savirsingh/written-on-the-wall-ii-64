# Why 12 is the minimum

Let $G$ be a finite simple connected graph on $n\ge 2$ vertices. Write $\Delta$ for its maximum degree, $\alpha$ for its independence number, $f$ for the order of its largest induced forest, and $r=n\bmod\Delta$. Since $f$ is a nonnegative integer, the conjecture fails precisely when

$$ f^2 < \alpha(1+r). $$

## The 12-vertex graph

Take the following three sets of vertices.

| Set | Vertices | Internal edges |
| --- | --- | --- |
| $A$ | $a_0=0,\ a_1=1,\ a_2=2$ | Independent |
| $X$ | $X_0=\{3,4\},\ X_1=\{5,6\},\ X_2=\{7,8\}$ | All six vertices form a clique |
| $Y$ | $\{9,10,11\}$ | All three vertices form a clique |

Join every member of $A$ to every member of $Y$. Join each vertex of $X_i$ to the two members of $A$ other than $a_i$. There are no edges from $X$ to $Y$.

The graph is connected. Each vertex of $A$ has four neighbors in $X$ and three in $Y$. Each vertex of $X$ has five neighbors in $X$ and two in $A$. Each vertex of $Y$ has two neighbors in $Y$ and three in $A$. Thus $\Delta=7$.

The independent set $A$ has size three. An independent set meeting $Y$ avoids $A$ and uses at most one vertex from each clique. An independent set using a vertex of $X_i$ and avoiding $Y$ can add only $a_i$. Hence $\alpha=3$.

The vertices $0,1,2,9$ induce a star, so $f\ge 4$. To prove $f\le 4$, choose any five vertices. Three vertices in either clique give a triangle. Two vertices in $Y$ together with any vertex of $A$ also give a triangle. This leaves three possible triples of counts $(|A'|,|X'|,|Y'|)$ for the chosen sets.

| Counts | A cycle among the five vertices |
| --- | --- |
| $(3,2,0)$ | The two vertices in $X'$ have a common neighbor in $A'$ and form a triangle with it. |
| $(3,1,1)$ | The two neighbors in $A'$ of the vertex in $X'$ are both adjacent to the vertex in $Y'$, giving a four-cycle. |
| $(2,2,1)$ | Each vertex in $X'$ has a neighbor in $A'$. A shared neighbor gives a triangle. Otherwise their two distinct neighbors in $A'$ and the vertex in $Y'$ give a path between the two vertices in $X'$, whose edge closes a five-cycle. |

Every five-vertex subset therefore contains a cycle, proving $f=4$. The inequality fails because $16=4^2<3(1+(12\bmod 7))=18$. [Formal witness and invariants](WowWitness.lean)

## Why 11 vertices cannot suffice

Suppose $n\le 11$. Since $r<\Delta$ and $n\ge\Delta+r$, we have $2r+1\le n$, hence $r\le 5$. A maximum independent set together with any outside vertex induces a star and isolated vertices. Such an outside vertex exists because $G$ has a positive degree. Consequently $f\ge\alpha+1$.

- If $\alpha=1$, the graph is complete and $r\le1$. Then $f^2\ge4\ge\alpha(1+r)$.
- If $\alpha\ge4$, then $f^2\ge(\alpha+1)^2\ge6\alpha\ge\alpha(1+r)$.
- If $\alpha=2$, a failure requires $f=3$. Choose nonadjacent vertices $x,y$. If each has an additional nonneighbor, take $u$ nonadjacent to $x$ and $v$ nonadjacent to $y$, both outside $\{x,y\}$. They are distinct since $\alpha=2$. On these four vertices the only possible edges lie on the path $x,v,u,y$. This is an induced forest on four vertices, contradicting $f=3$. Hence $x$ or $y$ has degree at least $n-2$. Now $r\le n-\Delta\le2$, too small for failure.
- If $\alpha=3$, failure requires $f=4$ and $r=5$. Since $\Delta\ge6$ and $n\ge\Delta+5$, the sole possibility is $n=11$, $\Delta=6$. [Numerical reduction](OrderReduction.lean) · [Case of independence number two](TwoLower.lean)

### The remaining 11-vertex case

Fix an independent triple $S=\{s_0,s_1,s_2\}$ and call the other eight vertices outsiders. Any two outsiders have a common neighbor in $S$. Otherwise, in the subgraph they induce together with $S$, every vertex of $S$ has degree at most one. Even with an edge between the outsiders, those five vertices induce a forest.

Every outsider meets at least two vertices of $S$. It must meet one by maximality of $S$. If it met only $s_i$, every other outsider would also meet $s_i$ by the common-neighbor property. This gives $s_i$ at least eight neighbors, contradicting $\Delta=6$.

Let $X_i$ be the outsiders missing $s_i$ and $Y$ the outsiders meeting all three vertices. The $X_i$ are disjoint. Each contains at least two vertices because $s_i$ has degree at most six among eight outsiders. Vertices $x\in X_i$ and $x'\in X_j$ with $i\ne j$ must be adjacent. They have exactly one common neighbor in $S$, so without the edge $xx'$ the five vertices $S\cup\{x,x'\}$ would induce a forest.

Each vertex of $X_i$ therefore has two neighbors in $S$ and at least four in the other two classes. This exhausts its degree bound. It follows, cycling through the classes, that all three $X_i$ have size two, that no edges lie within an $X_i$ or between $X_i$ and $Y$, and that $|Y|=2$.

Take both vertices of $X_0$, the vertices $s_0,s_1$, and any $y\in Y$. Their induced subgraph is a tree. Its four edges join $s_1$ to both vertices of $X_0$ and to $y$, and join $y$ to $s_0$. This contradicts $f=4$. Every smaller order has now been ruled out. [Formal 11-vertex argument](NoEleven.lean) · [Minimum-order theorem](MinimumOrder.lean)
