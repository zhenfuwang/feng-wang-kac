import FengWangKac.BoltzmannNormalizedGibbs

/-! # The masked fraction of close pairs under the particle density -/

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

theorem close_count (ρ : ℝ) (V : Configuration n) :
    pairs (fun i j => closePair ρ (extract i j V)) ≤ n * peakCount ρ Finset.univ V := by
  have he (i : Fin n) : (∑ j, if i < j then closePair ρ (extract i j V) else 0) ≤
      peakCount ρ Finset.univ V := by
    refine le_trans ?_ (ballCount_le ρ Finset.univ V (V i))
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · exact le_refl _
    exact (closePair_range _ _).1
  simpa only [pairs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he i)

theorem perParticle_close (hn : 2 ≤ n) (ρ : ℝ) (V : Configuration n) :
    perParticle (closePair ρ) V ≤ 2 * ballMass ρ V := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  have hh : 0 < (n:ℝ)-1 := by linarith only [hn']
  rw [perParticle,pairAverage,inv_mul_le_iff₀ hp,inv_mul_le_iff₀ hh]
  refine (close_count ρ V).trans ?_
  rw [← count_occupancy (by omega)]
  unfold ballMass
  have he := (occupancy_bounds (by omega : 0 < n) ρ Finset.univ V).1
  linarith only [mul_le_mul_of_nonneg_right hn' (mul_nonneg hp.le he)]

theorem masked_close_le (hn : 2 ≤ n) (hτ : 0 < τ) (ρ : ℝ) (V : Configuration n) :
    maskedMean (crowdMask ρ τ) (closePair ρ) V ≤
      2 * (crowded ρ τ).indicator (ballMass ρ) V := by
  by_cases hv : V ∈ crowded ρ τ
  · rw [indicator_of_mem hv]
    refine le_trans ?_ (perParticle_close hn ρ V)
    rw [perParticle,← maskedMean_one]
    refine mul_le_mul_of_nonneg_left (pairs_mono fun i j _ => ?_) (normalization_pos hn).le
    exact mul_le_mul_of_nonneg_right (ramp_range _).2 (closePair_range _ _).1
  simp [maskedMean,pairs,crowdMask_zero hτ hv,hv]

theorem masked_close_nonneg (hn : 2 ≤ n) (ρ τ : ℝ) (V : Configuration n) :
    0 ≤ maskedMean (crowdMask ρ τ) (closePair ρ) V := by
  refine mul_nonneg (normalization_pos hn).le
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split
  · exact mul_nonneg (ramp_range _).1 (closePair_range _ _).1
  exact le_rfl

theorem ShellDensity.masked_close (W : Rate) (h : ShellDensity f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16)
    (hF : EntropyPair F (tensorDensity f)) :
    expectation F (maskedMean (crowdMask (r^4) (r^10)) (closePair (r^4))) ≤
      5/2 * entropyScale F f := by
  have hn' : 0 < n := by omega
  have hr := hs.pos
  have hm := crowd_masks (n := n) (r^4) (r^10) W
  have hi := hm.mean (F := F) (U := closePair (r^4)) fun i j _ =>
    closePair_integrable hF.integrable_left _ i j
  refine (expected_upper hF ((h.rare hs hn' he hF).scale two_pos.le) hi.1
    (masked_close_le hn (by positivity) _)).trans_eq ?_
  ring

theorem RegularSlice.masked_close (W : Rate) (h : RegularSlice f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16)
    (hF : EntropyPair F (tensorDensity f)) :
    expectation F (maskedMean (crowdMask (r^4) (r^10)) (closePair (r^4))) ≤
      5/2 * entropyScale F f :=
  ShellDensity.masked_close W h.shellDensity hs hn he hF

end FengWangKac.Boltzmann
