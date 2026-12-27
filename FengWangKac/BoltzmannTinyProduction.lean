import FengWangKac.BoltzmannCloseProbability
import FengWangKac.BoltzmannShellProduction

/-! # Treatment of the entire innermost velocity ball -/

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

def closeCost (a L : ℝ) := 1 + exp 1 * ballFactor a L / 2

def tinyCost (a m L B : ℝ) :=
  meanCost (projectionFactor a m L B) + 1 + gainConstant m L B * closeCost a L

theorem closeCost_pos (ha : 0 < a) (hL : 0 < L) : 0 < closeCost a L := by
  have hp := ballFactor_pos ha hL
  unfold closeCost
  positivity

theorem tinyCost_pos (ha : 0 < a) (hL : 0 < L) (m : ℝ) (hB : 0 < B) :
    0 < tinyCost a m L B :=
  add_pos_of_pos_of_nonneg (add_pos (meanCost_pos _) one_pos)
    (mul_nonneg (gainConstant_nonneg _ _ hB.le) (closeCost_pos ha hL).le)

theorem ShellDensity.tiny_fraction (hf : ShellDensity f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hn : 2 ≤ n) (he : ρ^4 ≤ (n:ℝ)⁻¹) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) :
    ρ * expectation F (perParticle (closePair ρ)) ≤ closeCost a L * entropyScale F f := by
  refine (mul_le_mul_of_nonneg_left (hf.close_fraction hr.le hn hF hx) hr.le).trans ?_
  have hb := ballFactor_pos hf.temperature hf.bound_pos
  have hc : 0 ≤ exp 1 * ballFactor a L / 2 := by positivity
  unfold closeCost entropyScale
  linarith only [mul_le_of_le_one_left hF.entropy_nonneg hu,mul_le_mul_of_nonneg_left he hc,
    mul_nonneg hc hF.entropy_nonneg,(by positivity : 0 ≤ (n:ℝ)⁻¹)]

theorem remainder_one (hn : 2 ≤ n) (W : Rate) (f : Velocity → ℝ) (V : Configuration n) :
    remainderStat (fun _ _ _ => 1) W f V = -sampleMean (projection W f) V := by
  rw [remainderStat,perParticle_centered hn,maskedMean_one,perParticle]
  ring

theorem SoftPart.tiny_production_of_input (h : SoftPart b γ W K) (hs : BelowSpeed W ρ)
    (hf : ShellInput W b f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hn : 2 ≤ n) (he : ρ^4 ≤ (n:ℝ)⁻¹) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    production W F f k ≤ tinyCost a m L b.betaTwo * entropyScale F f := by
  have hn' : 0 < n := by omega
  obtain ⟨h₁,h₂⟩ := h.masked_production_of_input hs hf hu hn (masks_one W n)
    hF.integrable_left hF.nonneg hx hi
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  have ha := (h.projection_square_of_input hs hf hr hu hn' hF).add
    (Expected.const (ParticleFisher.law F) (n:ℝ)⁻¹)
  have hj := expected_upper hF ha h₁ (fun V => (remainder_one hn W f V).trans_le
    ((neg_le_abs _).trans (tiny_projection hr he W f V)))
  have hk := hf.tiny_fraction hr hu hn he hF hx
  have hg := gainConstant_nonneg m L b.second_pos.le
  have hh : maskedMean (n := n) (fun _ _ _ => 1) (closePair ρ) = perParticle (closePair ρ) :=
    funext (maskedMean_one _)
  rw [hh,mul_assoc (gainConstant _ _ _)] at h₂
  refine h₂.trans ((add_le_add hj (mul_le_mul_of_nonneg_left hk hg)).trans ?_)
  rw [tinyCost,add_mul,add_mul,one_mul,← mul_assoc (gainConstant _ _ _)]
  exact add_le_add (add_le_add le_rfl (le_add_of_nonneg_left hF.entropy_nonneg)) le_rfl

theorem RegularSlice.tiny_fraction (hf : RegularSlice f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hn : 2 ≤ n) (he : ρ^4 ≤ (n:ℝ)⁻¹) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) :
    ρ * expectation F (perParticle (closePair ρ)) ≤ closeCost a L * entropyScale F f :=
  ShellDensity.tiny_fraction hf.shellDensity hr hu hn he hF hx

theorem SoftPart.tiny_production (h : SoftPart b γ W K) (hs : BelowSpeed W ρ)
    (hf : RegularSlice f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hn : 2 ≤ n) (he : ρ^4 ≤ (n:ℝ)⁻¹) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    production W F f k ≤ tinyCost a m L b.betaTwo * entropyScale F f :=
  SoftPart.tiny_production_of_input h hs (hf.shellInput h) hr hu hn he hF hx hi

end FengWangKac.Boltzmann
