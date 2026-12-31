import FengWangKac.BoltzmannLocalPartComponents

/-! # Cancellation of the linear collision term on every relative speed band -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem restricted (hi : PairIntegrable W g) (hm : Measurable g)
    (hle : ∀ e, W' e ≤ W e) : PairIntegrable W' g := by
  rw [PairIntegrable,pair_move]
  apply W'.pair.law_integrable.mpr
  refine (weighted_int hi).norm.mono'
    (W'.measurable.mul (difference_meas hm)).aestronglyMeasurable (ae_of_all _ fun e => ?_)
  change ‖W' e * Viscosity.difference g e‖ ≤ ‖W e * Viscosity.difference g e‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (W'.nonneg e),
    abs_of_nonneg (W.nonneg e)]
  exact mul_le_mul_of_nonneg_right (hle _) (abs_nonneg _)

theorem zero (hg : PositiveDensity g) (hi : PairIntegrable W g) :
    Integrable (projection W g) (hg.law : Measure Velocity) ∧
    (∫ v, projection W g v ∂(hg.law : Measure Velocity)) = 0 := by
  refine ⟨?_,(hg.integral_law _).trans (hi.projection_mass hg)⟩
  apply (integrable_weighted hg.integrable (ae_of_all _ fun v => (hg.pos v).le)
    (projection W g)).mpr
  simpa only [mul_comm] using hi.projection_integrable hg

theorem excess_integrable (hg : PositiveDensity g) (hi : PairIntegrable W g) :
    Integrable (Boltzmann.excess W g) (pairReference hg) := by
  apply (pairReference_integrable hg _).mpr
  simp_rw [mul_comm (product g g _),excess_product hg]
  exact hi.generator

theorem excess_mass (hg : PositiveDensity g) (hi : PairIntegrable W g) :
    (∫ p, Boltzmann.excess W g p ∂pairReference hg) = 0 := by
  rw [pairReference_integral]
  simp_rw [mul_comm (product g g _),excess_product hg]
  exact hi.generator_mass

theorem near (W : Rate) (g : Velocity → ℝ) (δ : ℝ) (p : Pair) :
    Boltzmann.excess (W.near δ) g p = if speed p ≤ δ then Boltzmann.excess W g p else 0 := by
  by_cases h : speed p ≤ δ <;> simp [Boltzmann.excess,Rate.near_eq,h]

theorem far (W : Rate) (g : Velocity → ℝ) (δ : ℝ) (p : Pair) :
    Boltzmann.excess (W.far δ) g p = if δ < speed p then Boltzmann.excess W g p else 0 := by
  by_cases h : δ < speed p <;> simp [Boltzmann.excess,Rate.far_eq,h]

theorem split_projection (hg : PositiveDensity g) (hm : Measurable g) (hi : PairIntegrable W g)
    (δ : ℝ) :
    ∀ᵐ v ∂(hg.law : Measure Velocity),
      projection W g v = projection (W.near δ) g v + projection (W.far δ) g v := by
  have hac : (hg.law : Measure Velocity) ≪ volume := withDensity_absolutelyContinuous _ _
  have he := (W.speed_partition δ).projected hg (restricted hi hm (W.near_le δ))
    (restricted hi hm (W.far_le δ))
  simpa only [one_mul] using hac.ae_le he

theorem linear_outside (hg : PositiveDensity g) (W : Rate) (h : δ < speed p) :
    Dissipative.coefficient W (slow g δ) g p = Boltzmann.excess W g p := by
  have ht (σ : Direction) : slow g δ (p,σ) = Viscosity.difference g (p,σ) := by
    simp [slow,adjust,before,h.not_ge]
  rw [Dissipative.coefficient,div_eq_iff (product_pos hg _).ne',excess_product hg]
  simp only [rateIntegral,ht,Jump.generator,pair_move]
  rfl

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
