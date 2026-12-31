import FengWangKac.BoltzmannHSLwmField

/-! # Fisher control of all fixed-order marginal densities -/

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

open Sharp Sharp.Cross

theorem selection_test (hf : PositiveDensity f₀) (h : EntropyPair F (tensorDensity f₀))
    (he : ExchangeableDensity F) (hk : k ≤ n) (ι : Fin k ↪ Fin n)
    (hm : Measurable P₀) :
    (Integrable (fun V => P₀ (select ι V) * F V) ↔
      Integrable (fun W => P₀ W * marginalDensity hk F W)) ∧
    (∫ V, P₀ (select ι V) * F V) = ∫ W, P₀ W * marginalDensity hk F W := by
  simpa only [select,mul_comm] using Sharp.Lower.marginal_test hf h he hk ι hm

theorem transfer (hf : PositiveDensity f₀) (h : EntropyPair F (tensorDensity f₀))
    (he : ExchangeableDensity F) (hk : k ≤ n) (hp : ParticleFisherBound F I) :
    ParticleFisherBound (marginalDensity hk F) I := by
  intro i X hx hc
  let ι := Fin.castLEEmb hk
  have hd := continuous_particleDivergence hx i
  have hs := hx.continuous.norm.pow 2
  obtain ⟨h₁,e₁⟩ := selection_test hf h he hk ι hd.measurable
  obtain ⟨h₂,e₂⟩ := selection_test hf h he hk ι hs.measurable
  have hi := (h.marginal hf hk).integrable_left
  have hj := h₁.mpr (hi.bdd_mul hd.aestronglyMeasurable
    ((compact_div_one hc i).exists_bound_of_continuous hd))
  have hu := h₂.mpr (hi.bdd_mul hs.aestronglyMeasurable
    ((compact_sq_norm hc).exists_bound_of_continuous hs))
  rw [← e₁,← e₂]
  refine le_of_tendsto_of_tendsto' (lift_limit (ι i) hj 1).abs
    ((lift_limit (ι i) hu 2).sqrt.const_mul I) fun m => ?_
  have hh := hp (ι i) _ (field_regular ι i hx m) (field_compact ι i hc m)
  simp only [field_div ι i hx,field,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc] at hh
  simpa only [pow_one] using hh

theorem bound (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) :
    ParticleFisherBound (marginalDensity hk (particles hf hb.folded hγ n t))
      (√(Fisher.information f₀)) := by
  have hl := LongTime.law hf hb.folded hγ hn ht
  exact transfer hf.density (hl.entropy_pair hf.density hf.bounds) hl.symmetric hk
    (physical hf hb hν hγ hg hd n ht)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
