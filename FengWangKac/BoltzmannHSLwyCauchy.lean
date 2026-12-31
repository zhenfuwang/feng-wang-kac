import FengWangKac.BoltzmannHSLwyGap

/-! # Cauchy convergence in total mean variation of predictive densities -/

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

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

variable {m : ℕ} {S : Sequence A₁}
variable {B₂ : ℕ → Configuration k → Velocity → ℝ}

variable {B : ∀ n, Conditional A₁ I n}
variable {f₂ : (ℕ → Velocity) → Velocity → ℝ}
variable {Y₁ : (ℕ → Velocity) × Velocity → ℝ}

variable {a₁ a₂ : ℝ}

theorem forecast_variation (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hl : TestBound (particleBump (N := 1) m) L) (h : k ≤ n) :
    (∫ p, |forecast B n p - forecast B k p| ∂S.μ.prod volume) ≤
      ((scale m * (1+I^2) + scale m * (1+I^2)) +
        (smallMass S B (scale m) + smallMass S B (scale m))) +
      (scale m)⁻¹ * (clipEnergy S B L n - clipEnergy S B L k) := by
  have hh := (forecast_high S B hl n).add (forecast_high S B hl k)
  have ht := (forecast_low S B (scale_pos m).le n).add (forecast_low S B (scale_pos m).le k)
  have hg := (clipEnergy_gap S B hl.nonneg h).scale (inv_nonneg.mpr (scale_pos m).le)
  exact (integral_mono ((forecast_int S B n).sub' (forecast_int S B k)).abs
    ((hh.add ht).add hg).integrable
    (fun p => clippedSquare_variation (forecast_nonneg B n p) (forecast_nonneg B k p)
      hl.nonneg (scale_pos m))).trans ((hh.add ht).add hg).le

def predictionClass (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (n : ℕ) :=
  (forecast_int S B n).toL1 _

theorem prediction_dist (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (n : ℕ) (Y : Lp ℝ 1 (S.μ.prod (volume : Measure Velocity))) :
    dist (predictionClass S B n) Y = ∫ p, |forecast B n p - Y p| ∂S.μ.prod volume := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (predictionClass S B n) Y,(forecast_int S B n).coeFn_toL1]
    with p hp hh
  rw [hp,Pi.sub_apply,Real.norm_eq_abs]
  exact congrArg (fun a => |a-Y p|) hh

theorem forecast_cauchy (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) :
    CauchySeq (predictionClass S B) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := hs.mul_const (1+I^2)
  have hl := smallMass_zero S B
  have he := (ht.add ht).add (hl.add hl)
  simp only [zero_mul,zero_add] at he
  obtain ⟨m,hm⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨L,hL⟩ := kernel_cost 1 m
  have hu := (clipEnergy_limit S B hL.nonneg).const_mul (scale m)⁻¹
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (ε/2) (half_pos hε)
  have hd {n k : ℕ} (hn : N ≤ n) (hk : N ≤ k) (h : k ≤ n) :
      dist (predictionClass S B n) (predictionClass S B k) < ε := by
    have hh := hN n hn k hk
    rw [Real.dist_eq,← mul_sub] at hh
    rw [prediction_dist]
    have hh' := integral_congr_ae (μ := S.μ.prod volume)
      (show (fun p => |forecast B n p - predictionClass S B k p|) =ᵐ[S.μ.prod volume]
        fun p => |forecast B n p - forecast B k p| from
        (forecast_int S B k).coeFn_toL1.mono fun p hp => congrArg (fun a => |forecast B n p-a|) hp)
    rw [hh']
    exact (forecast_variation S B hL h).trans_lt
      ((add_lt_add hm ((le_abs_self _).trans_lt hh)).trans_eq (add_halves ε))
  refine ⟨N,fun n hn k hk => ?_⟩
  rcases le_total k n with h|h
  · exact hd hn hk h
  rw [dist_comm]
  exact hd hk hn h

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
