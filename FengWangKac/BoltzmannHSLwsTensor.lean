import FengWangKac.BoltzmannHSLwsPair

/-! # Factorization of strong cluster points under entropic chaos -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation Continuation.PairLimit Continuation.Viscosity
variable {u₁ : ℝ → Velocity → ℝ} {f₁ : Velocity → ℝ}
variable {P₁ : Scheme b γ f₀} {ρ : ℕ → ℕ}

open Partial.Smoothing

theorem empty_tensor {F : Configuration 0 → ℝ} (hf : FisherLaw F I) (hg : (∫ v, f₁ v) = 1) :
    F = tensorDensity f₁ := by
  funext V
  have he : (∫ W, F W) = ∫ W : Configuration 0, tensorDensity f₁ W :=
    hf.mass.trans (tensorDensity_mass_one hg).symm
  have h₁ (W : Configuration 0) : F W = F V := congrArg F (Subsingleton.elim _ _)
  have h₂ (W : Configuration 0) : tensorDensity f₁ W = tensorDensity f₁ V :=
    congrArg (tensorDensity f₁) (Subsingleton.elim _ _)
  have hs := hf.mass
  simp_rw [h₁,h₂,integral_const,smul_eq_mul] at he
  simp_rw [h₁,integral_const,smul_eq_mul] at hs
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hs.trans_ne one_ne_zero)) he

theorem Chain.tensor_point (hz : Chain b γ f₀ I Z) (ht : 0 ≤ t)
    (hf : PositiveDensity (u₁ t)) (hc : CompactChaos.Point Z u₁ t)
    (he : ∀ n, 2 ≤ n → EntropyPair (Z n t) (tensorDensity (u₁ t))) (hk : 0 < k) :
    Tendsto (fun n => embed (block Z k n t)) atTop (𝓝 (embed (tensorDensity (u₁ t)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := ((hc.const_mul (2*k:ℝ)).sqrt)
  rw [mul_zero,sqrt_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop k] with n hn hg
  rw [dist_embed (hz.member hn hg ht).integrable (tensorDensity_integrable hf.integrable),
    variation,block,dif_pos hg]
  exact (hz.symmetric hn ht).sharp_pinsker (he n hn) hf hk hg

theorem Limit.tensor_of_point (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z) (ht : 0 ≤ t)
    (hf : PositiveDensity (u₁ t)) (hc : CompactChaos.Point Z u₁ t)
    (he : ∀ n, 2 ≤ n → EntropyPair (Z n t) (tensorDensity (u₁ t))) (k : ℕ) :
    U k t =ᵐ[volume] tensorDensity (u₁ t) := by
  rcases (Nat.zero_le k).eq_or_lt with hk|hk
  · subst k
    exact EventuallyEq.of_eq (empty_tensor (hu.law hz 0 ht) hf.mass)
  have hl : Tendsto (fun j => embed (block Z k (φ j) t)) atTop (𝓝 (embed (U k t))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (hu.point k ht).congr' ?_
    filter_upwards [large hu.strict k] with j hj
    exact (dist_embed (hz.member hj.1 (Nat.le_of_succ_le hj.2) ht).integrable
      (hu.integrable k _ ht)).symm
  have hh := tendsto_nhds_unique hl ((hz.tensor_point ht hf hc he hk).comp hu.strict.tendsto_atTop)
  have hi := tensorDensity_integrable (N := k) hf.integrable
  exact (embed_ae (hu.integrable k _ ht)).symm.trans (hh ▸ embed_ae hi)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
