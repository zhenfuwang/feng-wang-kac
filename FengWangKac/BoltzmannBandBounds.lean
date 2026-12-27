import FengWangKac.BoltzmannBandFlux

/-! # Uniform band hypotheses for the high-energy counting argument -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

structure BandBounds (W : Rate) (f : Velocity → ℝ) (m δ s B : ℝ) : Prop where
  level : 1 ≤ m
  decay : 0 < δ
  saving : s ∈ Ioc (0:ℝ) (1/2)
  amplitude : 1 ≤ B
  density : PositiveDensity f
  measurable : Measurable f
  active : ActiveLog W f
  tail : Expected (density.law : Measure Velocity) (highMark m) (B * bandTail δ m ^ 16)
  kernel : ∀ p, |excess W f p| ≤ B / bandTail δ m * eitherMark m p
  loss : ∀ p, -excess W f p ≤ B * bandGrowth s m * eitherMark m p +
    B / bandTail δ m * bothMark m p
  square : ∀ p, squareGainLog W f p ≤ B * bandGrowth s m * eitherMark m p +
    B * (m*√m) * bothMark m p

def bandAmplitude (b : Angular) (γ ν₀ a C L : ℝ) :=
  1 + linearMoment C a + outerCost γ L b.betaTwo (a/128) +
    separatedAmplitude b γ L (angularSaving ν₀) + 18*L^2*b.betaTwo

theorem OuterBand.bounds (hz : OuterBand W γ m) (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (h : SoftPart b γ W K) :
    BandBounds W f m (a/128) (angularSaving ν₀) (bandAmplitude b γ ν₀ a C L) := by
  have ha := hf.bounds.decay
  have hd : 0 < a/128 := by positivity
  have ht := linearMoment_nonneg hf.bounds.upper_pos.le a
  have hc := outerCost_nonneg hγ hf.logControl.nonneg b.second_pos.le hd
  have hs := separatedAmplitude_nonneg b γ (angularSaving ν₀) hf.logControl.nonneg
  have hl := b.second_pos
  have hu : 0 ≤ 18*L^2*b.betaTwo := by positivity
  let B := bandAmplitude b γ ν₀ a C L
  have hB : 1 ≤ B := by unfold B bandAmplitude; linarith only [ht,hc,hs,hu]
  have hx : linearMoment C a ≤ B := by unfold B bandAmplitude; linarith only [hc,hs,hu]
  have hy : outerCost γ L b.betaTwo (a/128) ≤ B := by
    unfold B bandAmplitude; linarith only [ht,hs,hu]
  have hv : separatedAmplitude b γ L (angularSaving ν₀) ≤ B := by
    unfold B bandAmplitude; linarith only [ht,hc,hu]
  have hw : 18*L^2*b.betaTwo ≤ B := by unfold B bandAmplitude; linarith only [ht,hc,hs]
  have he := hz.flux hf hγ hb h hd hv hy hw
  exact ⟨hz.one,hd,⟨angularSaving_pos hb.exponent.2,(angularSaving_lt hb.exponent.1).le⟩,
    hB,hf.density,hf.continuous.measurable,hz.active hf,
    (hf.bounds.high_mark hf.density m).trans (mul_le_mul_of_nonneg_right hx (by positivity)),
    hz.excess hγ h hf hd hy,fun p => (he p).1,fun p => (he p).2⟩

theorem BandBounds.pos (h : BandBounds W f m δ s B) : 0 < B :=
  one_pos.trans_le h.amplitude

theorem BandBounds.growth (h : BandBounds W f m δ s B) : 1 ≤ bandGrowth s m :=
  bandGrowth_one (h.saving.2.trans (by norm_num)) h.level

end FengWangKac.Boltzmann
