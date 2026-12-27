import FengWangKac.BoltzmannMaxwellPairDual
import FengWangKac.BoltzmannFrequency
import FengWangKac.BoltzmannReflection
import FengWangKac.BoltzmannMaxwellParameters

/-! # Restriction of angular densities and convergence of their second moments -/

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
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem Angular.second_mono (h : ∀ s, b₁ s ≤ b₂ s) (e σ : Direction) :
    secondWeight b₁ (dot e σ) ≤ secondWeight b₂ (dot e σ) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_dot e σ) 2
  rw [sq_abs,one_pow] at he
  exact mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr he)

theorem Angular.beta_mono (h : ∀ s, b₁ s ≤ b₂ s) : b₁.betaTwo ≤ b₂.betaTwo :=
  integral_mono (b₁.second_integrable pole) (b₂.second_integrable pole) (second_mono h pole)

theorem truncatedAngle_measurable (b : Angular) (ε : ℝ) :
    Measurable (truncatedAngle b ε) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) b.measurable measurable_const

theorem truncatedAngle_nonneg (b : Angular) (ε c : ℝ) : 0 ≤ truncatedAngle b ε c := by
  unfold truncatedAngle
  split
  · exact b.nonneg _
  exact le_rfl

theorem truncatedAngle_le (b : Angular) (ε c : ℝ) : truncatedAngle b ε c ≤ b c := by
  unfold truncatedAngle
  split
  · exact le_rfl
  exact b.nonneg _

theorem eventually_angle (hb : b.Folded) (c : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), truncatedAngle b ε c = b c := by
  by_cases hz : b c = 0
  · exact Eventually.of_forall fun ε => by simp [truncatedAngle,hz]
  have hl : Tendsto cos (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [cos_zero] using (continuous_cos.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
  filter_upwards [hl.eventually (lt_mem_nhds (hb c hz).2)] with ε h
  exact if_pos h.le

def truncatedSecond (b : Angular) (ε : ℝ) :=
  ∫ σ, secondWeight (truncatedAngle b ε) (dot pole σ) ∂surface

theorem truncatedSecond_limit (hb : b.Folded) :
    Tendsto (truncatedSecond b) (𝓝[>] (0:ℝ)) (𝓝 b.betaTwo) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun σ => secondWeight b (dot pole σ)) ?_ ?_ (b.second_integrable pole) ?_
  · filter_upwards with ε
    exact ((measurable_const.sub ((measurable_dot pole).pow_const 2)).mul
      ((truncatedAngle_measurable b ε).comp (measurable_dot pole))).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with σ
    have he := pow_le_pow_left₀ (abs_nonneg _) (abs_dot pole σ) 2
    rw [sq_abs,one_pow] at he
    rw [Real.norm_of_nonneg (show 0 ≤ secondWeight (truncatedAngle b ε) (dot pole σ)
      from mul_nonneg (sub_nonneg.mpr he) (truncatedAngle_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (truncatedAngle_le _ _ _) (sub_nonneg.mpr he)
  filter_upwards with σ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_angle hb (dot pole σ)] with ε h
  simp only [secondWeight,h]

def angleCut (b : Angular) (ε : ℝ) : Angular :=
  if h : 0 < truncatedSecond b ε then
    ⟨truncatedAngle b ε,truncatedAngle_measurable b ε,truncatedAngle_nonneg b ε,h⟩ else b

theorem angleCut_eq (h : 0 < truncatedSecond b ε) :
    (angleCut b ε).value = truncatedAngle b ε := by rw [angleCut,dif_pos h]

theorem angleCut_le (b : Angular) (ε c : ℝ) : angleCut b ε c ≤ b c := by
  rw [angleCut]
  split
  · exact truncatedAngle_le _ _ _
  exact le_rfl

theorem angleCut_folded (hb : b.Folded) (ε : ℝ) : (angleCut b ε).Folded := by
  intro c h
  exact hb c ((lt_of_lt_of_le (((angleCut b ε).nonneg c).lt_of_ne h.symm)
    (angleCut_le b ε c)).ne')

theorem angleCut_limit (hb : b.Folded) :
    Tendsto (fun ε => (angleCut b ε).betaTwo) (𝓝[>] (0:ℝ)) (𝓝 b.betaTwo) := by
  refine (truncatedSecond_limit hb).congr' ?_
  filter_upwards [(truncatedSecond_limit hb).eventually (lt_mem_nhds b.second_pos)] with ε he
  rw [Angular.betaTwo,angleCut_eq he,truncatedSecond]

end FengWangKac.Boltzmann
