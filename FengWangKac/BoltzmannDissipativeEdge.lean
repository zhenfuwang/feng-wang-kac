import FengWangKac.BoltzmannDissipativeReversal

/-! # Dissipation for one labeled pair in the cutoff master operator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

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
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem value_test (z : State n) (hF : Integrable F) :
    Integrable (fun V => F V * value z V) := by
  simpa only [mul_comm] using hF.bdd_mul (value_meas z).aestronglyMeasurable
    ⟨1,value_bound z⟩

theorem value_sq_bound (z : State n) (V : Configuration n) : ‖value z V ^ 2‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (value_bound z V)


theorem recoil_integral (hp : PositiveDensity g) (hw : W.pair.Bounded L)
    (hij : i ≠ j) (z : State n) :
    Integrable (recoil hij g (value z)) (W.particle hij).law ∧
    (∫ V, tensorDensity g V * value z V * Boltzmann.step W i j (value z) V) =
      ∫ Y, recoil hij g (value z) Y ∂(W.particle hij).law := by
  let J := W.particle hij
  have hi := tensorDensity_integrable (N := n) hp.integrable
  have ht := value_test z hi
  have hz := (value_meas z).aestronglyMeasurable (μ := volume)
  have hj := Rate.bounded_particle hij hw
  have hq : Integrable (recoil hij g (value z)) J.law := by
    have he := hj.test_move ht hz (value_bound z)
    refine he.congr (ae_of_all _ fun Y => ?_)
    change (value z ((particleReversal hij Y).1) - value z Y.1) * _ = _
    rw [mul_comm]
    rfl
  have he : (∫ V, tensorDensity g V * value z V * Boltzmann.step W i j (value z) V) =
      ∫ Y, recoil hij g (value z) Y ∂J.law := by
    rw [step_eq W hij]
    exact Jump.test_generator (J := J) (g := fun V => tensorDensity g V * value z V)
      (f := value z) hq
  exact ⟨hq,he⟩

theorem angular_identity (W : Rate) (p : Pair) (D₀ : Event → ℝ) (a b : ℝ) :
    (∫ σ, W (p, σ) * (a * (D₀ (p, σ) * b)) ∂surface) =
      a * (rateIntegral W D₀ p * b) := by
  rw [rateIntegral,← integral_mul_const,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => by ring)

theorem Charge.charge_integral (hc : Charge g D₀) (hp : PositiveDensity g)
    (hw : W.pair.Bounded L) (hij : i ≠ j) (z : State n) :
    Integrable (chargeTerm hij D₀ g (value z)) (W.particle hij).law ∧
    (∫ Y, chargeTerm hij D₀ g (value z) Y ∂(W.particle hij).law) =
      ∫ V, value z V ^ 2 *
        (rateIntegral W D₀ (extract i j V) * remaining g (separate hij V).2) := by
  let J := W.particle hij
  have hz := (value_meas z).aestronglyMeasurable (μ := volume)
  have h₀ := pairIntegrable_of_bounded hw hp.integrable
  have ha : Integrable (chargeTerm hij D₀ g (value z)) J.law :=
    by
      have hm : AEStronglyMeasurable (fun Y : Attempt n => value z Y.1 ^ 2) J.law :=
        J.source_meas (f := fun V => value z V ^ 2) (hz.pow 2)
      exact (hc.tensor_weight h₀ hp hij).bdd_mul hm ⟨1,fun Y => value_sq_bound z Y.1⟩
  refine ⟨ha,?_⟩
  rw [Jump.disintegrate ha]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  exact angular_identity W (extract i j V) D₀ (value z V ^ 2) (remaining g (separate hij V).2)

theorem Charge.edge (hc : Charge g D₀) (hp : PositiveDensity g) (hw : W.pair.Bounded L)
    (hij : i ≠ j) (z : State n) :
    2 * (∫ V, tensorDensity g V * value z V * Boltzmann.step W i j (value z) V) ≤
      ∫ V, value z V ^ 2 *
        (rateIntegral W D₀ (extract i j V) * remaining g (separate hij V).2) := by
  obtain ⟨hq,he⟩ := recoil_integral hp hw hij z
  obtain ⟨ha,hh⟩ := hc.charge_integral hp hw hij z
  rw [he,← hh]
  exact pairing_bound (W := W) hij hq ha (reversal_bound hc hp hij (value z))

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
