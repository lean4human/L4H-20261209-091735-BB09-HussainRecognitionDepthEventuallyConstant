# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eventual constancy of deterministic recognition depth (Hussain Question 3)

## Original statement

    Let $\Sigma$ be a finite alphabet with at least two letters, and let $L\subseteq\Sigma^*$ be closed under scattered subwords. Assume that $\operatorname{Hom}(L)$ and $\operatorname{Het}(L)$ are finite. For $n\ge 1$ let $h^{\mathrm{rd}}_L(n)$ be the minimum deterministic decision-tree depth for identifying a word promised to lie in $L(n)=L\cap\Sigma^n$.
    
    Is it true that for every such $\Sigma$ and $L$ there exist integers $N\ge 1$ and $d\ge 0$ such that $h^{\mathrm{rd}}_L(n)=d$ for every $n\ge N$?

## Source or original work

    Shahid Hussain, Decision trees for subword-closed languages over arbitrary finite alphabets, arXiv:2611.27454v1, 20 November 2026. §6, Question 3 (p. 19), under Theorem 1(c) (pp. 6–7). See §2, Definitions 1 and 3–8 (pp. 2–4), and §3, Definitions 9–10 (p. 6).

## Definitions and assumptions

    A scattered subword is obtained by deleting letters while preserving the order of the remaining letters. Finiteness of $\operatorname{Hom}(L)$ and $\operatorname{Het}(L)$ means that both exponent sets
    $$
    \{e\in\mathbb{Z}_{\ge 0}\mid \exists a,b\in\Sigma,\ a\ne b,\ a^e b a^e\in L\},
    \qquad
    \{e\in\mathbb{Z}_{\ge 0}\mid \exists a,b\in\Sigma,\ a\ne b,\ a^e b^e\in L\}
    $$
    are finite. Each dimension is the maximum of its exponent set, with value zero when the set is empty.
    
    For a nonempty $L(n)$, a deterministic decision tree has a single unlabeled edge leaving the root, queries one coordinate at each internal non-root node, and has distinct letter labels on the outgoing edges of that node. A query returns the input letter at its coordinate. Leaves are labeled by words of $L(n)$. Every promised word has a compatible complete path, and every complete path compatible with that word ends at a leaf labeled by the word. Tree depth is the maximum number of query nodes over all root-to-leaf paths. When $L(n)$ is empty, $h^{\mathrm{rd}}_L(n)=0$.
