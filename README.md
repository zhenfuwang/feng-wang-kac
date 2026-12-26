# Kac's particle approximation

This Lean 4 project follows Xuanrui Feng and Zhenfu Wang,
[Quantitative Kac's particle approximation for the Landau equation with Coulomb interactions](https://arxiv.org/abs/2612.05077v1).
All section and theorem numbers refer to arXiv v1.

## Scope and order

1. **Original paper (in progress).** Formalize the direct Landau–Coulomb argument, including the finite-time estimate, the marginal bound and uniform-in-time propagation of chaos.
2. **Sharper Landau rates (pending).** First establish the finite-time normalized entropy rate of order `1/N`. Then address optimal local rates in the sense of Lacker. Keep the normalized full entropy distinct from the unnormalized marginal entropy.
3. **Boltzmann (pending).** Start the analogous formalization after the Landau program is complete.

## Build and check

Install [elan](https://github.com/leanprover/elan). The project pins Lean and mathlib to v4.24.0.

```sh
lake exe cache get
lake build
lake test
```

The first module, [Basic](FengWangKac/Basic.lean), defines three-dimensional velocities, configurations, tensorized densities and the energy localization of Definition 3.1. The main theorems of the paper remain open.
