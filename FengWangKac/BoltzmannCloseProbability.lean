import FengWangKac.BoltzmannShellVariance
import FengWangKac.BoltzmannProfileMap

/-! # The probability of a close pair from the normalized two-label entropy bound -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

theorem pair_block_le (hn : 2 ≤ n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f)) (hx : ExchangeableDensity F) :
    blockD F f 2 ≤ 2 * normalizedEntropy F (tensorDensity f) := by
  have hi := hx.normalized_marginal hF hf (by decide : 0 < 2) hn
  rw [blockD_eq hn]
  rw [normalizedEntropy,Nat.cast_ofNat] at hi
  exact (inv_mul_le_iff₀ two_pos).mp hi

theorem close_young (hx : 0 ≤ x₁) (ρ : ℝ) (p : Pair) :
    x₁*closePair ρ p ≤ ell x₁ 1 + exp 1 * closePair ρ p := by
  unfold closePair
  split
  · linarith only [ell_young hx one_pos 1]
  simp [ell_nonneg hx one_pos]

theorem ShellDensity.close_probability (h : ShellDensity f a m L) (hr : 0 ≤ ρ)
    (hn : 2 ≤ n) (hF : EntropyPair F (tensorDensity f)) (hx : ExchangeableDensity F)
    (hi : i ≠ j) :
    (∫ V, F V * closePair ρ (extract i j V)) ≤
      2 * normalizedEntropy F (tensorDensity f) + exp 1 * (ballFactor a L * ρ^3) := by
  obtain ⟨u₁,u₂,hp⟩ := profile_exists hx hF h.density hn
  have hv := expected_of_rows (closePair_measurable ρ) (fun p => (closePair_range _ p).1)
    (h.ball hr)
  rw [(hp.pair_test hi (closePair_measurable ρ)).2,← pair_change h.density]
  have hj : Integrable (fun p => u₂ p * closePair ρ p) (pairReference h.density) := by
    have hh := hp.int_b.bdd_mul (closePair_measurable ρ).aestronglyMeasurable
      ⟨1,fun p => (Real.norm_of_nonneg (closePair_range _ p).1).trans_le (closePair_range _ p).2⟩
    simpa only [mul_comm] using hh
  have ht := hv.scale (exp_pos 1).le
  refine (integral_mono hj (hp.pair_cost.1.add'' ht.integrable)
    (fun p => close_young (hp.nb p) ρ p)).trans ?_
  rw [integral_add hp.pair_cost.1 ht.integrable,hp.pair_cost.2]
  exact add_le_add (pair_block_le hn h.density hF hx) ht.le

theorem constant_pairs (n : ℕ) (c : ℝ) :
    pairs (fun _ _ : Fin n => c) = ((n:ℝ)-1) * (n*(c/2)) := by
  have hh := pair_projection (fun _ : Fin n => c/2)
  simpa only [add_halves,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

theorem ShellDensity.close_fraction (h : ShellDensity f a m L) (hr : 0 ≤ ρ)
    (hn : 2 ≤ n) (hF : EntropyPair F (tensorDensity f)) (hx : ExchangeableDensity F) :
    expectation F (perParticle (closePair ρ)) ≤
      normalizedEntropy F (tensorDensity f) + exp 1 * ballFactor a L / 2 * ρ^3 := by
  have hh := pairAverage_integral (F := F) (K := closePair ρ) fun i j _ =>
    closePair_integrable hF.integrable_left ρ i j
  rw [perParticle_expectation,hh.2,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pairs_mono fun i j hij =>
    h.close_probability hr hn hF hx hij.ne) (normalization_pos hn).le).trans_eq ?_
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (n:ℝ) ≠ 0 := by linarith only [hn']
  have h₁ : (n:ℝ)-1 ≠ 0 := by linarith only [hn']
  rw [constant_pairs,normalization,mul_assoc,inv_mul_cancel_left₀ h₁,inv_mul_cancel_left₀ h₀]
  ring

theorem RegularSlice.close_probability (h : RegularSlice f a m L) (hr : 0 ≤ ρ)
    (hn : 2 ≤ n) (hF : EntropyPair F (tensorDensity f)) (hx : ExchangeableDensity F)
    (hi : i ≠ j) :
    (∫ V, F V * closePair ρ (extract i j V)) ≤
      2 * normalizedEntropy F (tensorDensity f) + exp 1 * (ballFactor a L * ρ^3) :=
  ShellDensity.close_probability h.shellDensity hr hn hF hx hi

theorem RegularSlice.close_fraction (h : RegularSlice f a m L) (hr : 0 ≤ ρ)
    (hn : 2 ≤ n) (hF : EntropyPair F (tensorDensity f)) (hx : ExchangeableDensity F) :
    expectation F (perParticle (closePair ρ)) ≤
      normalizedEntropy F (tensorDensity f) + exp 1 * ballFactor a L / 2 * ρ^3 :=
  ShellDensity.close_fraction h.shellDensity hr hn hF hx

end FengWangKac.Boltzmann
