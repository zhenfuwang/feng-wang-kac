import FengWangKac.BoltzmannStaticScalar

/-! # Single-site entropy under a quadratic lower bound on the logarithm -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}

def energyMean (g : Velocity → ℝ) := ∫ v, weight 0 v * g v

structure Reference (g : Velocity → ℝ) (m : ℕ) (C M : ℝ) : Prop where
  law : PositiveDensity g
  level : 0 ≤ C
  floor : ∀ v, -log (g v) ≤ C * weight 0 v
  energy : Integrable (fun v => weight 0 v * g v)
  budget : 0 ≤ M
  tail : Expected volume (fun v => (weight 0 v)^(m+1) * g v) M

theorem wpos (v : Velocity) : 0 < weight 0 v := Real.rpow_pos_of_pos (bracket_pos v) _

theorem site_scalar (hf : Site f I 0) (hg : Reference g m C M)
    (hs : Expected volume (siteWeight f 0) (B * siteCost f I 0))
    (hR : 1 ≤ R) :
    velocityEntropy f g ≤
      ((logCost m * B + C * M) / R^m) * siteCost f I 0 +
        ((2+C)*R) * velocityL1 f g + C*(energyMean f - energyMean g) := by
  have hp := logCost_pos m
  have hC := hg.level
  have hR' := zero_lt_one.trans_le hR
  have hd : Expected volume (fun v => |f v - g v|) (velocityL1 f g) :=
    ⟨(hf.density.integrable.sub hg.law.integrable).abs,le_rfl⟩
  have hz : Expected volume (fun v => weight 0 v * f v - weight 0 v * g v)
      (energyMean f - energyMean g) :=
    ⟨hf.moment.sub hg.energy,(integral_sub hf.moment hg.energy).le⟩
  have h₁ : 0 ≤ logCost m / R^m := by positivity
  have h₂ : 0 ≤ C / R^m := by positivity
  have h₃ : 0 ≤ (2+C)*R := by positivity
  have he := (((hs.scale h₁).add (hg.tail.scale h₂)).add (hd.scale h₃)).add (hz.scale hC)
  have hu := fun v => (scalar (hf.density.nonneg v) (hg.law.pos v)
    (wpos v).le hC (hg.floor v) hR m).trans (add_le_add_right
      (add_le_add_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf.moment_nonneg v)) h₁) _) _) _)
  refine (integral_mono ?_ he.integrable hu).trans (he.le.trans ?_)
  · have ha := hf.density.integrable.aemeasurable
    refine integrable_of_le_of_le
      (ha.mul (ha.div hg.law.integrable.aemeasurable).log).aestronglyMeasurable
      (ae_of_all _ fun v => Uniformization.density_floor_entropy (hf.density.nonneg v) (hg.law.pos v))
      (ae_of_all _ hu) (hf.density.integrable.sub hg.law.integrable) he.integrable
  · have hh := le_mul_of_one_le_right (mul_nonneg h₂ hg.budget) hf.one_le
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

end Static
end Late
end FengWangKac.Boltzmann
