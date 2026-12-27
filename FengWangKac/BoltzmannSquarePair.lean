import FengWangKac.BoltzmannMaskedFlux
import FengWangKac.BoltzmannSpeedProduction

/-! # From the squared jump logarithm to an angular integral for a particle pair -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

def squareGainLog (W : Rate) (f : Velocity → ℝ) (p : Pair) :=
  ∫ σ, W (p,σ) * logIncrement f p σ ^ 2 ∂surface

def logCap (m L : ℝ) := 2 * max |log (m^2)| |log (L^2)|

theorem RegularSlice.log_cap (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    |logIncrement f p σ| ≤ logCap m L := by
  let g := relativeProfile a f
  have hi (p : Pair) : product g g p ∈ Icc (m^2) (L^2) := by
    refine ⟨h.pair_lower p,?_⟩
    rw [sq]
    exact mul_le_mul (h.upper _) (h.upper _) (h.profile_pos _).le h.bound_pos.le
  have hl := sq_pos_of_pos h.floor
  have hp (p : Pair) := hl.trans_le (hi p).1
  rw [logIncrement,h.ratio_eq,gainRatio,log_div (hp _).ne' (hp _).ne',logCap,two_mul]
  exact (abs_sub _ _).trans (add_le_add (log_bound hl (hi _)) (log_bound hl (hi _)))

theorem RegularSlice.square_finite (h : RegularSlice f a m L) (hw : W.pair.Bounded K)
    (hi : i ≠ j) (hF : Integrable F) :
    Integrable ((W.particle hi).squareFlux F (tensorDensity f)) (W.particle hi).law := by
  let J := W.particle hi
  let G : Configuration n → ℝ := tensorDensity f
  have hg : Integrable G := tensorDensity_integrable h.density.integrable
  have hm : AEStronglyMeasurable (fun z => log (G (J.target z) / G z.1) ^ 2) J.law :=
    (((J.target_meas hg.1).aemeasurable.div (J.source_meas hg.1).aemeasurable).log.pow_const
      (2 : ℕ)).aestronglyMeasurable
  have hb (z : Attempt n) : ‖log (G (J.target z) / G z.1) ^ 2‖ ≤ logCap m L ^ 2 := by
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    dsimp only [J,G]
    rw [Rate.particle_target,tensor_ratio h.density hi]
    exact h.log_cap _ _
  have ht := ((Rate.bounded_particle hi hw).source hF).bdd_mul hm ⟨_,hb⟩
  simpa only [Jump.squareFlux,J,G,mul_comm] using ht

theorem squareGainLog_integral (hf : PositiveDensity f) (W : Rate) (F : Configuration n → ℝ)
    (hi : i ≠ j) (V : Configuration n) :
    (∫ σ, (W.particle hi).rate (V,σ) *
      (W.particle hi).squareFlux F (tensorDensity f) (V,σ) ∂surface) =
      F V * squareGainLog W f (extract i j V) := by
  simp only [Jump.squareFlux,Rate.particle_target,tensor_ratio hf hi]
  change (∫ σ, W (extract i j V,σ) *
    (F V * logIncrement f (extract i j V) σ ^ 2) ∂surface) = _
  simp only [mul_left_comm (W _) (F V),integral_const_mul,squareGainLog]

theorem squareGainLog_integrable (h : RegularSlice f a m L) (hw : W.pair.Bounded K)
    (hi : i ≠ j) (hF : Integrable F) :
    Integrable (fun V => F V * squareGainLog W f (extract i j V)) := by
  have he := ((W.particle hi).law_integrable.mp (h.square_finite hw hi hF)).integral_prod_left
  simp_rw [squareGainLog_integral h.density W F hi] at he
  exact he

end FengWangKac.Boltzmann
