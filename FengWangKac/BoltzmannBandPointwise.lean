import FengWangKac.BoltzmannBandPrice

/-! # A pointwise split between the centered fluctuation and high-energy tails -/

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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

theorem high_unmasked_le (hτ : 0 < τ) (m : ℝ) (V : Configuration n) (Z : Configuration n → ℝ) :
    (1-highWeight m τ V) * Z V ≤ (highGood m τ).indicator (fun X => |Z X|) V := by
  by_cases hv : V ∈ highGood m τ
  · rw [indicator_of_mem hv]
    have hr : highWeight m τ V ∈ Icc (0:ℝ) 1 := ramp_range _
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hr.2)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr.1))
  rw [indicator_of_notMem hv,highWeight_one hτ hv,sub_self,zero_mul]

theorem BandBounds.large_pointwise (h : BandBounds W f m δ s B) (hn : 2 ≤ n)
    (he : 1 ≤ (n:ℝ)*bandTail δ m^8) (hK : 0 ≤ K) (hv : V ∈ lowEnergy K n) :
    maskedUpper (highMask m (bandQuota δ B m)) W f V ≤
      (highGood m (bandQuota δ B m)).indicator (fun X => |perParticle (centered W f) X|) V +
      bandLoss B K * bandGrowth s m *
        (highRare m (bandQuota δ B m)).indicator (highFraction m) V := by
  have ht := bandQuota_pos h.decay h.pos.le m
  let c := highWeight m (bandQuota δ B m) V
  have hc : c ∈ Icc (0:ℝ) 1 := ramp_range _
  have hu := high_unmasked_le ht m V (perParticle (centered W f))
  rw [maskedUpper,weighted_remainder hn _ _ _ V c]
  by_cases hz : V ∈ highRare m (bandQuota δ B m)
  · rw [indicator_of_mem hz]
    have hs := h.mask_square hn (high_masks m (bandQuota δ B m) W) hK hv
    have hb := h.pos
    have hg := bandGrowth_pos s h.level
    have hx := highFraction_nonneg m V
    have hy := (mul_le_mul_of_nonneg_left (h.proj_rare (by omega) hz) hc.1).trans
      (mul_le_of_le_one_left (by positivity) hc.2)
    unfold bandLoss
    unfold c at *
    linarith only [hu,hs,hy,h.price hn he hz]
  simp only [c,highWeight_zero ht hz,highMask_zero ht hz,indicator_of_notMem hz,maskedMean,
    pairs,zero_mul,mul_zero,sub_zero,add_zero,ite_self,Finset.sum_const_zero] at hu ⊢
  exact hu

theorem BandBounds.small_pointwise (h : BandBounds W f m δ s B) (hn : 2 ≤ n)
    (hK : 0 ≤ K) (hv : V ∈ lowEnergy K n) :
    maskedUpper (fun _ _ _ => 1) W f V ≤
      bandLoss B K * bandGrowth s m * highFraction m V +
      (B+B^2)*B*bandGrowth s m * bandTail δ m^16 := by
  have hs := h.mask_square hn (masks_one W n) hK hv
  have hb := h.pos
  have hg := bandGrowth_pos s h.level
  have hx := highFraction_nonneg m V
  rw [maskedUpper,remainderStat,perParticle_centered hn,maskedMean_one (excess W f),
    ← perParticle]
  unfold bandLoss
  linarith only [hs,h.proj_mean (by omega) V,
    show 0 ≤ (2*B+(B+B^2)*B)*bandGrowth s m*highFraction m V by positivity]

end FengWangKac.Boltzmann
