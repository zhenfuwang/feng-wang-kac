import FengWangKac.BoltzmannSoftBalance
import FengWangKac.BoltzmannEntropyRemoval

/-! # Removing both the energy restriction and the collision cutoffs -/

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

theorem SoftProduction.truncated (hp : SoftProduction b γ a m L K) (hn : 2 ≤ n)
    (he : GoodCut b ε) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hK : 0 ≤ K)
    (hd : softBias a m L γ b ε ≤ (n:ℝ)⁻¹) (hu : SoftSolution b γ u T a m L)
    (ht : t ∈ Icc 0 T) :
    let y := hu.initial.datum.truncated hn he.folded hγ ε t
    EntropyPair y (tensorDensity (u t)) ∧ normalizedEntropy y (tensorDensity (u t)) ≤
      (n:ℝ)⁻¹ * (exp ((K+1)*t)-1) := by
  let hw := cutoff_frequency he.folded hγ he.range.1 he.range.2
  let p := (n:ℝ)⁻¹
  let D := exp ((K+1)*t)
  let Z := fun j : ℕ => retained (lowEnergy j n) (tensorDensity (u 0))
  let B' := fun j => (p * (-log (Z j)) + p) * D - p
  have h₀ := hu.initial
  have hf := hu.slice t ht
  have hm : Tendsto Z atTop (𝓝 1) := h₀.datum.retained_one hn
  have hb : Tendsto B' atTop (𝓝 (p*(D-1))) := by
    simpa only [log_one,neg_zero,mul_zero,zero_add,mul_sub,mul_one] using
      (((((hm.log one_ne_zero).neg.const_mul p).add_const p).mul_const D).sub_const p)
  dsimp only [GaussianDatum.truncated]
  rw [regularized_eq hn he.folded hγ he.range.1 he.range.2]
  refine entropy_strong_limit (Q := fun _ => tensorDensity (u t)) hn
    (h₀.datum.portion_flow_limit hn hw t) (ae_of_all _ fun _ => tendsto_const_nhds)
    (h₀.datum.bounded_law hn hw ht.1).mass (tensorDensity_mass_one hf.mass)
    (ae_of_all _ (tensorDensity_pos hf.density.pos)) ?_ hb
  filter_upwards [hm.eventually (lt_mem_nhds zero_lt_one)] with j hz
  have hs := lowEnergy_sector j n
  have hx := h₀.datum.portion_law h₀.density h₀.bounds (show 0 < Z j from hz)
  have hinit := conditioned_entropy (show 0 < Z j from hz) (tensorDensity_pos h₀.density.pos)
    (h₀.datum.portion_ae j n)
  refine ⟨(hx.flow hs hn hw ht.1).entropy hs hf.density hf.bounds,?_⟩
  have h := hp.balance hn he hl hγ hK hd hu hs hx ht
  rw [hinit] at h
  exact le_sub_iff_add_le.mpr h

theorem SoftProduction.entropy (hp : SoftProduction b γ a m L K) (hn : 2 ≤ n)
    (hb : b.Folded) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hK : 0 ≤ K)
    (hu : SoftSolution b γ u T a m L) (ht : t ∈ Icc 0 T) :
    let y := hu.initial.datum.solution hn hb hγ t
    EntropyPair y (tensorDensity (u t)) ∧ normalizedEntropy y (tensorDensity (u t)) ≤
      (n:ℝ)⁻¹ * (exp ((K+1)*t)-1) := by
  refine hu.initial.datum.entropy_limit hn hb hγ ht.1 (Q := fun _ => u t)
    (hu.slice t ht).density (fun _ => tendsto_const_nhds) ?_ tendsto_const_nhds
  filter_upwards [eventually_good_cut hb,(softBias_limit hb hl a m L).eventually
    (Iic_mem_nhds (by positivity : 0 < (n:ℝ)⁻¹))] with ε he hd
  exact hp.truncated hn he hl hγ hK hd hu ht

end FengWangKac.Boltzmann
