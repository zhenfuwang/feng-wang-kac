import FengWangKac.BoltzmannPairDeparture

/-! # Bounds on the excess ratio after cancellation of the equilibrium product -/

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

variable {g' : Velocity → ℝ} {d' l' : ℝ}

theorem GaussianC2.excess_ratio (hf : GaussianC2 f C a) (hg : GaussianC2 g' D a)
    (hd : GaussianC2 (f-g') A a) (he : Equilibrium g') (hc : 0 < c) (hca : c < a)
    (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (ha : Axial W)
    (hi : Integrable (fun σ => W (p,σ)) surface)
    (hp : PositiveDensity f) (hd' : 0 < d') (hl : ∀ v, bell d' l' v ≤ f v) :
    |excess W f p| ≤ (pairAmplitude C D A a c/(2*d'^2)) * b.betaTwo *
      (speedCost p * (speed p)^γ) * exp ((l'-c)*energy p) := by
  let U := 1/2 * (pairAmplitude C D A a c * speedCost p * (speed p)^γ * b.betaTwo)
  have hu : 0 ≤ U := by
    have hC := hf.nonneg
    have hD := hg.nonneg
    have hA := hd.nonneg
    have hs := speedCost_nonneg p
    have hr := speed_nonneg p
    have ht := b.second_pos
    unfold U pairAmplitude
    positivity
  have hh : |W.pair.generator (product f f) p| ≤ pairEnvelope U c p := by
    refine (hf.pair_generator hg hd he hc hca hb hw ha hi).trans_eq ?_
    unfold pairEnvelope U
    ring
  refine (excess_of_generator hp hd' hl hu hh).trans_eq ?_
  unfold U
  ring

theorem GaussianC2.maxwell_ratio (hf : GaussianC2 f C a) (hg : GaussianC2 g' D a)
    (hd : GaussianC2 (f-g') A a) (he : Equilibrium g') (hc : 0 < c) (hca : c < a)
    (hb : b.Folded) (hcut : b.Cutoff)
    (hp : PositiveDensity f) (hd' : 0 < d') (hl : ∀ v, bell d' l' v ≤ f v) (p : Pair) :
    |excess (full b 0) f p| ≤ 8*(pairAmplitude C D A a c/(2*d'^2))*b.betaTwo *
      (1+energy p) * exp ((l'-c)*energy p) := by
  have hh := hf.excess_ratio hg hd he hc hca hb (W := full b 0) (γ := 0) (fun _ => le_rfl)
    (full_axial b 0) ((maxwell_frequency hcut).integrable p) hp hd' hl
  rw [Real.rpow_zero,mul_one] at hh
  have hu : 0 ≤ pairAmplitude C D A a c / (2*d'^2) := by
    have hC := hf.nonneg
    have hD := hg.nonneg
    have hA := hd.nonneg
    unfold pairAmplitude
    positivity
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have hs : speedCost p ≤ 8*(1+energy p) := by linarith only [speedCost_energy p]
  refine (mul_le_mul_of_nonneg_left hs (mul_nonneg hu b.second_pos.le)).trans_eq ?_
  ring

end FengWangKac.Boltzmann
