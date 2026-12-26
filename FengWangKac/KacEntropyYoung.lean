import FengWangKac.KacEntropyYoungWeight

/-!
# The entropy cost of avoiding the diagonals

The density bounds are only needed on the support of the compact energy
multiplier. They give the same constant for every diagonal cutoff index.
The absolute difference estimate controls the correction in either direction.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {ψ : ℝ → ℝ} {F : Configuration N → ℝ} {d C δ : ℝ}

theorem localEntropyCost_abs_sub_le (A : Configuration N → Configuration N)
    (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hd : 0 < d) (hδ : 0 < δ) (n : ℕ) (V : Configuration N)
    (he : V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C) :
    |localEntropyCost (localEntropyWeight ψ n) F A V / N -
      localEntropyWeight ψ n V * dissipationDensity F A V| ≤
      δ * (localEntropyWeight ψ n V * dissipationDensity F A V) +
      localEntropyYoungConstant d C / δ *
        (tsupport (ψ ∘ energy)).indicator
          (fun W => collisionForm W (fun i => particleGradient (diagonalCutoff n) i W)) V := by
  rw [KacEntropyYoung.cost_difference (hc.differentiable (by simp)),localEntropyWeight_apply]
  by_cases hv : V ∈ tsupport (ψ ∘ energy)
  · rw [indicator_of_mem hv]
    exact KacEntropyYoung.normalized hN hδ hd (he hv).1 (he hv).2
      (hb _ ((Nat.cast_nonneg N).trans (energy_ge_count V))) V (A V)
      (fun i => particleGradient (diagonalCutoff n) i V) (diagonalCutoff n V)
  · have hz : (ψ ∘ energy) V = 0 := image_eq_zero_of_notMem_tsupport hv
    change ψ (energy V) = 0 at hz
    simp only [indicator_of_notMem hv,hz,zero_mul,mul_zero,zero_div,abs_zero,add_zero,le_refl]

/-- Lower estimate for use before global dissipation integrability is known. -/
theorem localEntropyCost_young (A : Configuration N → Configuration N)
    (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hd : 0 < d) (hδ : 0 < δ) (n : ℕ) (V : Configuration N)
    (he : V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C) :
    (1 - δ) * localEntropyWeight ψ n V * dissipationDensity F A V ≤
      localEntropyCost (localEntropyWeight ψ n) F A V / N +
      localEntropyYoungConstant d C / δ *
        (tsupport (ψ ∘ energy)).indicator
          (fun W => collisionForm W (fun i => particleGradient (diagonalCutoff n) i W)) V := by
  linarith only [(abs_le.mp (localEntropyCost_abs_sub_le A hN hc hb hd hδ n V he)).1]

/-- Upper estimate with the same constant. -/
theorem localEntropyCost_young_upper (A : Configuration N → Configuration N)
    (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hd : 0 < d) (hδ : 0 < δ) (n : ℕ) (V : Configuration N)
    (he : V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C) :
    localEntropyCost (localEntropyWeight ψ n) F A V / N ≤
      (1 + δ) * localEntropyWeight ψ n V * dissipationDensity F A V +
      localEntropyYoungConstant d C / δ *
        (tsupport (ψ ∘ energy)).indicator
          (fun W => collisionForm W (fun i => particleGradient (diagonalCutoff n) i W)) V := by
  linarith only [(abs_le.mp (localEntropyCost_abs_sub_le A hN hc hb hd hδ n V he)).2]

theorem localEntropyCost_young_ae (A : Configuration N → Configuration N)
    (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hd : 0 < d) (hδ : 0 < δ) (n : ℕ)
    (he : ∀ᵐ V ∂volume, V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C) :
    ∀ᵐ V ∂volume, (1 - δ) * localEntropyWeight ψ n V * dissipationDensity F A V ≤
      localEntropyCost (localEntropyWeight ψ n) F A V / N +
      localEntropyYoungConstant d C / δ *
        (tsupport (ψ ∘ energy)).indicator
          (fun W => collisionForm W (fun i => particleGradient (diagonalCutoff n) i W)) V :=
  he.mono (fun V hV => localEntropyCost_young A hN hc hb hd hδ n V hV)

end FengWangKac
