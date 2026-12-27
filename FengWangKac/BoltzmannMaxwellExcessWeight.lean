import FengWangKac.BoltzmannDecayingExcess
import FengWangKac.BoltzmannCenterTransfer

/-! # Absorbing polynomial growth into a product energy weight -/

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

theorem absorb_pair_polynomial (h : c < δ) (p : Pair) :
    (1+energy p)*exp (c*energy p) ≤
      (1+(δ-c)⁻¹)*energyWeight δ p.1*energyWeight δ p.2 := by
  have hh := sub_pos.mpr h
  have he := energy_nonneg p
  have hx := add_one_le_exp ((δ-c)*energy p)
  have hy : 1+energy p ≤ (1+(δ-c)⁻¹)*exp ((δ-c)*energy p) := by
    rw [add_mul,one_mul]
    refine add_le_add (one_le_exp (by positivity)) ?_
    rw [le_inv_mul_iff₀ hh]
    exact (le_add_of_nonneg_right zero_le_one).trans hx
  refine (mul_le_mul_of_nonneg_right hy (exp_pos _).le).trans_eq ?_
  rw [energyWeight,energyWeight,mul_assoc,← exp_add,mul_assoc,← exp_add,energy]
  congr 2
  ring

theorem MaxwellParameters.excess (h : MaxwellParameters a τ B' δ r) :
    ∃ (K c : ℝ), 0 < K ∧ 0 < c ∧
      ∀ {μ : Measure Velocity} [IsProbabilityMeasure μ], LaplaceBound μ τ →
      ∀ {b : Angular}, b.Folded → b.Cutoff → ∀ {t : ℝ}, 0 ≤ t → ∀ v w,
      |excess (full b 0) (wildDensity b a μ t) (v,w)| ≤
        K*b.betaTwo*exp (-c*b.betaTwo*t)*energyWeight δ v*energyWeight δ w := by
  obtain ⟨K,c,hK,hc,he⟩ := maxwell_excess h.temperature h.variance h.larger
  have hg := sub_pos.mpr h.gap
  refine ⟨K*(1+(δ-(1/(2*a)-1/(2*B')))⁻¹),c,by positivity,hc,?_⟩
  intro μ hμ hl b hf hb t ht v w
  refine (he hl hf hb ht (v,w)).trans ?_
  rw [mul_assoc _ (1+energy (v,w))]
  refine (mul_le_mul_of_nonneg_left (absorb_pair_polynomial h.gap (v,w))
    (mul_nonneg (mul_nonneg hK.le b.second_pos.le) (exp_pos _).le)).trans_eq ?_
  ring

theorem MaxwellParameters.centered (h : MaxwellParameters a τ B' δ r) :
    ∃ (K c : ℝ), 0 < K ∧ 0 < c ∧
      ∀ {μ : Measure Velocity} [IsProbabilityMeasure μ], LaplaceBound μ τ →
      ∀ {b : Angular}, b.Folded → b.Cutoff → ∀ {t : ℝ}, 0 ≤ t → ∀ v w,
      |Boltzmann.centered (full b 0) (wildDensity b a μ t) (v,w)| ≤
        K*b.betaTwo*exp (-c*b.betaTwo*t)*energyWeight δ v*energyWeight δ w := by
  obtain ⟨K,c,hK,hc,he⟩ := h.excess
  have ha := gaussianFactor_pos h.moment
  refine ⟨K*(1+2*gaussianFactor (a+τ) (r*δ)),c,by positivity,hc,?_⟩
  intro μ hμ hl b hf hb t ht v w
  obtain ⟨hd,_,hu⟩ := (maxwell_continuum hb h.temperature h.variance hl ht).2.2.2 t ht
  have hg := hu.weight h.weight h.power h.moment
  have hp := b.second_pos
  refine (centered_weight hd hg (by positivity) (he hl hf hb ht) v w).trans_eq ?_
  ring

end FengWangKac.Boltzmann
