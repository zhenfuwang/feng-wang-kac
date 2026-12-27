import FengWangKac.BoltzmannRatioEnvelope
import FengWangKac.BoltzmannWeightedRelaxation

/-! # The cutoff-uniform time-decaying excess estimate for Maxwell molecules -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem maxwell_excess (ha : 0 < a) (hτ : 0 ≤ τ) (hB' : a+τ < B') :
    ∃ (K k : ℝ), 0 < K ∧ 0 < k ∧
      ∀ {μ : Measure Velocity} [IsProbabilityMeasure μ], LaplaceBound μ τ →
      ∀ {b : Angular}, b.Folded → b.Cutoff → ∀ {t : ℝ}, 0 ≤ t → ∀ p,
      |excess (full b 0) (wildDensity b a μ t) p| ≤
        K*b.betaTwo*exp (-k*b.betaTwo*t)*(1+energy p)*
          exp ((1/(2*a)-1/(2*B'))*energy p) := by
  obtain ⟨B,hB,hB₁⟩ := exists_between hB'
  have hp := (add_pos_of_pos_of_nonneg ha hτ).trans hB
  have hp' := hp.trans hB₁
  have hca : 1/(2*B') < 1/(2*B) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith only [hB₁])
  obtain ⟨A,k,hA,hk,hdec⟩ := maxwell_relaxation ha hτ hB
  let C := heatRatio a (B-τ)*thermalScale (B-τ)
  let D := heatRatio (a/2) (B-(a/2+τ))*thermalScale (B-(a/2+τ))
  let K := 8*(pairAmplitude C D A (1/(2*B)) (1/(2*B'))/(2*smearFloor a τ^2))
  have hK : 0 < K := by
    have hc : a < B-τ := by linarith
    have hd : a/2 < B-(a/2+τ) := by linarith
    have hC : 0 < C := mul_pos (heatRatio_pos ha hc) (thermalScale_pos (ha.trans hc))
    have hD : 0 < D := mul_pos (heatRatio_pos (half_pos ha) hd)
      (thermalScale_pos ((half_pos ha).trans hd))
    have hF := smearFloor_pos ha τ
    unfold K pairAmplitude localInflation
    positivity
  refine ⟨K,k,hK,hk,?_⟩
  intro μ hμ h b hf hb t ht p
  have hu := (maxwell_continuum hb ha hτ h ht).2.2.1
  have hh := hu.bounds t (right_mem_Icc.mpr ht)
  have hw := wildDensity_derivatives hb ha hτ h hB ht
  have he := equilibrium_derivatives ha (temperature_nonneg μ) h.temperature_le hB
  refine (hw.maxwell_ratio he (hdec h hb ht) (thermal_equilibrium _ _) (by positivity) hca
    hf hb (hu.density t (right_mem_Icc.mpr ht)) hh.lower_pos hh.lower p).trans_eq ?_
  unfold K C D pairAmplitude
  ring

end FengWangKac.Boltzmann
