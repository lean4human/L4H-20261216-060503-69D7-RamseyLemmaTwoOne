# Weight of a ball in the tournament out-neighborhood distance

## Original statement

Suppose the vertex weights of a tournament sum to one and are at most $1/L$ for some $L>0$. In the weighted symmetric-difference distance between out-neighborhoods, every ball with nonnegative radius $\rho$ has weight at most $4\rho+2/L$.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Vertex sets are finite, and weights and capacities are real-valued. The ordered tournament, capacity, and candidate conditions are those stated at the cited locator.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 2.1, Lemma 2.1

Let $L>0$ be a real number and let $p$ be a weighting of $T$ such that $p(z)\leq 1/L$ for every $z\in V$. Then for every $y\in V$ and every real number $\rho\geq 0$, we have $p(\mathcal{B}_{p}(y,\rho))\leq 4\rho+2/L$.
