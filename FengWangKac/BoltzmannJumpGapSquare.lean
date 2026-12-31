import FengWangKac.BoltzmannJumpGapCost

/-! # Squared particle discrepancy controlled by the full normalized entropy dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

variable {k : Fin n}

theorem swing_linear (hw : W.pair.Bounded K) (hle : ∀ x, W x ≤ W' x) (h : i ≠ j)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V,F V) ≤ 1)
    (he : Equilibrium g) (hg : PositiveDensity g)
    (hf : (W'.particle h).FiniteTerms F (tensorDensity g)) (d : ℝ) :
    2*d*swing W h F ≤ 4*d^2*K + costPair W' F (tensorDensity g) i j := by
  let J := W.particle h
  have hb := Rate.bounded_particle h hw
  obtain ⟨hj,hc,hs⟩ := cost_subrate he hg hle h hp hf
  have ha : ∀ᵐ x ∂J.law, 2*d*|J.move F x| ≤
      2*d^2*(F x.1 + F (J.target x)) + eventLoss F i j x := by
    filter_upwards [J.ae_first hp,J.ae_target hp,hs] with x hx hy hz
    rw [Jump.move,abs_sub_comm,eventLoss]
    have ht : J.target x = nextState i j x := Rate.particle_target _ _ _
    rw [← ht] at hz ⊢
    exact gap_linear hx hy (fun h0 => by
      by_contra h1
      exact (hz (lt_of_le_of_ne hx (Ne.symm h1))).ne' h0) d
  have hu := integral_mono_ae ((hb.move hi).abs.const_mul (2*d))
    ((((hb.source hi).add'' (hb.target hi)).const_mul (2*d^2)).add'' hj) ha
  rw [integral_const_mul,integral_add (((hb.source hi).add'' (hb.target hi)).const_mul _)
    hj,integral_const_mul,integral_add (hb.source hi) (hb.target hi),
    hb.source_integral hi,hb.target_integral hi] at hu
  have hh := (frequency_upper hb hi hp).trans (mul_le_of_le_one_right hw.nonneg hm)
  refine hu.trans (add_le_add ?_ hc)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg d)]

theorem swing_square (hw : W.pair.Bounded K) (hle : ∀ x, W x ≤ W' x) (h : i ≠ j)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V,F V) ≤ 1)
    (he : Equilibrium g) (hg : PositiveDensity g) (hn : 2 ≤ n) (hx : ExchangeableDensity F)
    (hf : FiniteProduction W' F g k) :
    swing W h F ^ 2 ≤ 8*K * dissipation W' F g := by
  rcases hw.nonneg.eq_or_lt with hK|hK
  · have hv := (swing_nn W h F).antisymm' ((swing_mass hw h hi hp hm).trans (by rw [← hK,mul_zero]))
    rw [hv,← hK]
    simp
  have hu := swing_linear hw hle h hi hp hm he hg (hf.pair _ _ h) (swing W h F / (4*K))
  rw [← twice_cost hn hx he hg hf h] at hu
  field_simp at hu
  linarith only [hu]

end Late
end FengWangKac.Boltzmann
