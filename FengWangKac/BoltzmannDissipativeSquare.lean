import FengWangKac.BoltzmannRestartPairChaos
import FengWangKac.BoltzmannDominated

/-! # Multiplying square-integrable states by a bounded observable -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}

def cap (x : ℝ) := min 1 (max 0 x)

theorem cap_range (x : ℝ) : cap x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem cap_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : cap x = x := by
  unfold cap
  rw [max_eq_right hx.1,min_eq_right hx.2]

theorem cap_cont : Continuous cap := continuous_const.min (continuous_const.max continuous_id)

theorem weight_mem (x z : State n) : MemLp (fun V => x V * cap (z V)) 2 := by
  refine (Lp.memLp x).mono ((Lp.aestronglyMeasurable x).mul
    (cap_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z))) ?_
  filter_upwards with V
  rw [norm_mul,Real.norm_of_nonneg (cap_range _).1]
  exact mul_le_of_le_one_right (norm_nonneg (x V)) (cap_range (z V)).2

def weight (x z : State n) := (weight_mem x z).toLp _

theorem weight_ae (x z : State n) : ∀ᵐ V, weight x z V = x V * cap (z V) :=
  (weight_mem x z).coeFn_toLp

theorem weight_pair (x y z : State n) :
    ⟪weight x z,y⟫_ℝ = ∫ V, x V * cap (z V) * y V := by
  rw [pairing]
  exact integral_congr_ae ((weight_ae x z).mono fun V hv => congrArg (· * y V) hv)

theorem weight_cont (x : State n) (hu : Tendsto U₀ ℓ (𝓝 z)) :
    Tendsto (fun i => weight x (U₀ i)) ℓ (𝓝 (weight x z)) := by
  let D := fun (y : State n) (V : Configuration n) => (x V * (cap (y V) - cap (z V)))^2
  have he (y) : ‖weight x y - weight x z‖^2 = ∫ V, D y V := by
    rw [norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (weight x y) (weight x z),weight_ae x y,weight_ae x z]
      with V hv ha hb
    unfold D
    rw [hv,Pi.sub_apply,ha,hb,mul_sub]
  have hh : Tendsto (fun i => ∫ V, D (U₀ i) V) ℓ (𝓝 (∫ V, D z V)) := by
    refine dominated_l2 hu (Lp.memLp x).integrable_sq ?_ ?_ ?_
    · filter_upwards with i
      have hm (y : State n) := cap_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable y)
      exact ((Lp.aestronglyMeasurable x).mul ((hm _).sub (hm _))).pow _
    · filter_upwards with i
      filter_upwards with V
      unfold D
      rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      have ha := cap_range (U₀ i V)
      have hb := cap_range (z V)
      have h₀ : -1 ≤ cap (U₀ i V) - cap (z V) := by linarith [ha.1,hb.2]
      have h₁ : cap (U₀ i V) - cap (z V) ≤ 1 := by linarith [ha.2,hb.1]
      nlinarith only [h₀,h₁]
    · intro a _
      filter_upwards with V
      intro hv
      exact (((cap_cont.continuousAt.tendsto.comp hv).sub_const (cap (z V))).const_mul (x V)).pow 2
  simp only [← he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using hh.sqrt

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
