import FengWangKac.BoltzmannJumpGapTimes
import FengWangKac.BoltzmannProfileCost
import FengWangKac.BoltzmannHSLwzDeFinetti

/-! # Duality for a linear collision observable -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}

def transfer (D₀ : Jump π₀) (U : E × Direction → ℝ) (x : E × Direction) :=
  U (D₀.flip x) - U x

theorem transfer_test (h : Test U M) (D₀ : Jump π₀) : Test (transfer D₀ U) (M+M) :=
  ⟨(h.measurable.comp D₀.flip.measurable).sub h.measurable,add_nonneg h.nonneg h.nonneg,
    fun x => (abs_sub (U (D₀.flip x)) (U x)).trans (add_le_add (h.bound _) (h.bound _))⟩

theorem transfer_integral [SFinite π₀] (hk : D₀.Bounded K) (hy : Integrable y π₀)
    (h : Test U M) :
    (∫ x, D₀.move y x * U x ∂D₀.law) =
      ∫ v, y v * (∫ σ, D₀.rate (v,σ) * transfer D₀ U (v,σ) ∂surface) ∂π₀ := by
  have h₁ := h.int (hk.source hy)
  have h₂ := h.int (hk.target hy)
  have h₃ := D₀.balanced.integrable_comp_of_integrable h₂
  have he := D₀.balanced.integral_comp' (fun x => y (D₀.target x) * U x)
  simp only [Function.comp_def,Jump.target_flip] at h₃ he
  refine Eq.trans (b := ∫ x, y x.1 * transfer D₀ U x ∂D₀.law) ?_ ?_
  · simp only [Jump.move,transfer,sub_mul,mul_sub]
    rw [integral_sub h₂ h₁,integral_sub h₃ h₁,he]
  · rw [Jump.disintegrate ((transfer_test h D₀).int (hk.source hy))]
    simp_rw [mul_left_comm (D₀.rate _) (y _),integral_const_mul]

def angularTest (P : Event → ℝ) (p : Pair) :=
  ∫ σ, transfer surfaceRate.pair P (p,σ) ∂surface

theorem angular_test (h : Test P 1) : Test (angularTest P) (surface.real univ * 2) := by
  have he : Test (transfer surfaceRate.pair P) 2 := by
    simpa only [one_add_one_eq_two] using transfer_test h surfaceRate.pair
  refine ⟨he.measurable.stronglyMeasurable.integral_prod_right'.measurable,
    mul_nonneg measureReal_nonneg zero_le_two,fun p => ?_⟩
  have hm : Measurable (fun σ => transfer surfaceRate.pair P (p,σ)) :=
    he.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun σ => transfer surfaceRate.pair P (p,σ)) surface :=
    (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ (fun σ => he.bound (p,σ)))
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs (integrable_const (2:ℝ))
    (fun σ => he.bound (p,σ))).trans_eq ?_)
  rw [integral_const,smul_eq_mul]

end Late
end FengWangKac.Boltzmann
