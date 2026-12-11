# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact mean first exit time from rectangular lattice clusters

## Original statement

    Find a precise expression for the mean first exit time $T(A,B)$ in terms of the two side lengths, valid for every pair of positive integers $A$ and $B$.
    
    The Lean target gives the following proposed evaluation. For each positive integer $L$, set
    
    $$\theta_{L,k}=\frac{\pi k}{L+1},\qquad s_{L,k}=\sum_{x=1}^{L}\sin(x\theta_{L,k})\qquad(1\le k\le L).$$
    
    Prove the identity
    
    $$T(A,B)=\frac{4}{AB(A+1)(B+1)}\sum_{k=1}^{A}\sum_{\ell=1}^{B}\frac{s_{A,k}^{\,2}s_{B,\ell}^{\,2}}{1-\tfrac12(\cos\theta_{A,k}+\cos\theta_{B,\ell})}.$$

## Source or original work

    Silvia Rognone and Vincenzo Nicosia, Clusters in randomly-coloured spatial networks, preprint version one, 2023. Page eleven in Section Four, subsection E, records the question of an exact formula in the two side lengths.

## Definitions and assumptions

    Let $A,B\in\mathbb Z_{>0}$ and let $R_{A,B}=\{0,\ldots,A-1\}\times\{0,\ldots,B-1\}\subset\mathbb Z^2$. At each step the walk $(X_t)_{t\ge 0}$ chooses uniformly among the four nearest neighbours of its current lattice point. Set
    
    $$\tau_{A,B}=\inf\{t\in\mathbb Z_{\ge 0}:X_t\notin R_{A,B}\},\qquad T(A,B)=\frac{1}{AB}\sum_{p\in R_{A,B}}\mathbb E_p[\tau_{A,B}],$$
    
    where $\mathbb E_p$ denotes expectation for the walk started at $p$.
