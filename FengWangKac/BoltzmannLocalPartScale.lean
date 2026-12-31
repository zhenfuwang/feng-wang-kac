import FengWangKac.BoltzmannLocalPartComparison

/-! # The relative speed scale with one expected neighbor -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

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
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

open Metric

def radius (n : ℕ) := (n:ℝ)^(-(1/3):ℝ)

def saving (α : ℝ) := 1 - 2*α/3

theorem saving_pos (hα : α < 3/2) : 0 < saving α := by unfold saving; linarith

theorem radius_pos (hn : 0 < n) : 0 < radius n := by unfold radius; positivity

theorem radius_small (hr : 0 < r) : ∀ᶠ n in atTop, radius n ≤ r :=
  ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (ge_mem_nhds hr)

theorem radius_cube (n : ℕ) : radius n ^ 3 = (n:ℝ)⁻¹ := by
  rw [radius,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num [Real.rpow_neg_one]

theorem sqrt_level (n : ℕ) (α : ℝ) :
    √(Growing.level (saving α) n) = radius n ^ (-α) := by
  rw [Growing.level,saving,Real.sqrt_eq_rpow,radius,← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

theorem level_lower (hn : 0 < n) (hα : 0 ≤ α) : 1 ≤ √(Growing.level (saving α) n) := by
  rw [Growing.level,saving,Real.one_le_sqrt]
  exact Real.one_le_rpow (by exact_mod_cast hn) (by linarith)

def volumePrice (M : ℝ) := 1 + (π*4/3)*M

theorem volumePrice_one (hM : 0 ≤ M) : 1 ≤ volumePrice M :=
  le_add_of_nonneg_right (by positivity)

theorem close_mean (hg : PositiveDensity g) (hu : ∀ v, g v ≤ M)
    (n : ℕ) (v : Velocity) :
    Expected (hg.law : Measure Velocity) (fun w => closePair (radius n) (v,w))
      (volumePrice M * (n:ℝ)⁻¹) := by
  have hm : Measurable (fun w => closePair (radius n) (v,w)) :=
    (closePair_measurable _).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable ((Metric.closedBall v (radius n)).indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall v _).measure_ne_top)
  refine expected_density hg hm (fun _ => (closePair_range _ _).1) ⟨hi,?_⟩ ?_
  · have hr : 0 ≤ radius n := by unfold radius; positivity
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
      Measure.real,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ π * 4 / 3),radius_cube]
    unfold volumePrice
    linarith only [show 0 ≤ (n:ℝ)⁻¹ by positivity]
  intro w
  rw [closePair_mem]
  by_cases hw : w ∈ Metric.closedBall v (radius n)
  · rw [indicator_of_mem hw,indicator_of_mem hw,one_mul]
    exact hu _
  rw [indicator_of_notMem hw,indicator_of_notMem hw,zero_mul]

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
