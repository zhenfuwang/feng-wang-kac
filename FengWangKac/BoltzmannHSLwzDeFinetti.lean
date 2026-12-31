import FengWangKac.BoltzmannHSLwzMixture

/-! # A static de Finetti theorem with a sharp integral Fisher estimate -/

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

variable {T₂ : Configuration n × Configuration k → ℝ}
variable {T₃ : Configuration n × Configuration (k+1) → ℝ}
variable {Y₂ : (ℕ → Velocity) × Configuration k → ℝ}
variable {H₁ : Configuration n → ℝ}

theorem Directs.test_error (hd : Directs S B f₂) (hε : 0 < ε)
    (ht : Measurable P₀) (hb : ∀ V, ‖P₀ V‖ ≤ 1) :
    |(∫ V, P₀ V ∂blockLaw (A₁ k)) - ∫ x, tensorTest (f₂ x) P₀ ∂S.μ| ≤
      k*(ε+ε) + k*ε := by
  obtain ⟨n,hn⟩ := hd.tail hε
  have he (m : ℕ) (hm : n ≤ m) :=
    mean_triangle (predict_density B m) (predict_density B n) hd.density
      (predict_meas B m) (predict_meas B n) (hn m hm) (hn n le_rfl)
  have hh := future_tensor S B he (ht.comp measurable_snd) (fun p => hb p.2)
  rw [← pull_integral (S.read (reversed n k)) ht]
  exact (abs_sub_le _ _ _).trans (add_le_add hh
    (mixed_test_compare (predict_meas B n) (predict_density B n)
      hd.joint hd.density ht hb (hn n le_rfl)))

theorem Directs.test (hd : Directs S B f₂) (ht : Measurable P₀) (hb : ∀ V, ‖P₀ V‖ ≤ 1) :
    (∫ V, P₀ V ∂blockLaw (A₁ k)) = ∫ x, tensorTest (f₂ x) P₀ ∂S.μ := by
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := ((hs.add hs).const_mul (k:ℝ)).add (hs.const_mul (k:ℝ))
  simp only [zero_add,mul_zero] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto' hh fun m => hd.test_error (scale_pos m) ht hb) (abs_nonneg _)))

theorem Directs.tensor (hd : Directs S B f₂) (hu : Consistent A₁ I) (k : ℕ) :
    A₁ k =ᵐ[volume] fun V => ∫ x, tensorDensity (f₂ x) V ∂S.μ := by
  have hi := (product_integrable (μ := S.μ) hd.joint hd.density k).integral_prod_right
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hu.law k).integrable hi
    fun s hs _ => ?_
  let J := s.indicator (fun _ => (1:ℝ))
  have hm : Measurable J := measurable_const.indicator hs
  have hb (W : Configuration k) : ‖J W‖ ≤ 1 := by
    simp only [J,Set.indicator]; split <;> simp
  have hh := (hd.test hm hb).trans ((mixed_test hd.joint hd.density hm hb).2)
  rw [(hu.law k).integral] at hh
  have hh' (B : Configuration k → ℝ) :
      (∫ W, J W * B W) = ∫ W in s, B W := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun W => by
      simp only [J,Set.indicator]; split <;> simp)
  exact (hh' (A₁ k)).symm.trans (hh.trans (hh' _))

/-- A consistent family of absolutely continuous symmetric particle laws with
the same one-label weak Fisher bound is a mixture of tensor powers of densities.
The average one-label Fisher cost of the directing density is bounded by the
square of that same constant. No velocity moment or entropy hypothesis is used. -/
theorem Consistent.deFinetti (hu : Consistent A₁ I) : Nonempty (DeFinetti A₁ I) := by
  obtain ⟨S⟩ := hu.sequence
  let B := fun n => Classical.choice (hu.conditional n)
  obtain ⟨f,hd⟩ := directs S B
  exact ⟨⟨S.μ,S.prob,f,hd.joint,hd.density,hd.tensor hu,hd.cost.sqrt_fisher⟩⟩

theorem Hierarchy.deFinetti (hu : Hierarchy b γ f₀ I U) (ht : 0 ≤ t) :
    Nonempty (DeFinetti (fun k => U k t) I) :=
  (hu.static ht).deFinetti

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
