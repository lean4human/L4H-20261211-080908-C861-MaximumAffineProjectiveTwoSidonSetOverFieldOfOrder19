# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum size of an affine projective 2-Sidon set over the field with 19 elements

## Original statement

    Let $A\subseteq\mathbb{F}_{19}$. Call $A$ a projective $2$-Sidon set if, for every coefficient class $[a:b:c]\in\mathrm{PG}(2,19)$ with $b^2-ac\ne0$, the equation $$auv+b(u+v)+c=0$$ has at most two unordered solutions $\{u,v\}\subseteq A$ with $u\ne v$. Determine the maximum possible value of $|A|$ among such sets.

## Source or original work

    Trureturing research preregistration, GitHub issue 43148, opened by ElonSG in 2026.

## Definitions and assumptions

    The preregistration fixes $q=19$ and $h=2$ in Nagy and Weiner's general problem and takes $A$ in the affine line $\mathbb{F}_{19}$. Replacing $(a,b,c)$ by $\lambda(a,b,c)$ for $\lambda\in\mathbb{F}_{19}^{\times}$ multiplies the discriminant by $\lambda^2$ and the left-hand side of the equation by $\lambda$, so all representatives give the same condition.
