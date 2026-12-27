import FengWangKac.BoltzmannPacketRows

/-! # A total variation estimate for mixed collision integrals -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}

def Close (μ ν : Measure Velocity) (r : ℝ) : Prop :=
  ∀ (P : Velocity → ℝ) (B : ℝ), Measurable P → (∀ v, ‖P v‖ ≤ B) →
    |(∫ v, P v ∂μ) - ∫ v, P v ∂ν| ≤ B*r

theorem Close.pair [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ₁]
    (he : Close μ ν r) (hG : Rows G₁ μ₁ B) :
    |meanPair G₁ μ μ₁ - meanPair G₁ ν μ₁| ≤ B*r := by
  rw [meanPair,meanPair,integral_prod _ hG.integrable,integral_prod _ hG.integrable]
  exact he _ _ hG.measurable.stronglyMeasurable.integral_prod_right'.measurable hG.row

theorem Close.square [IsFiniteMeasure μ] [IsFiniteMeasure ν] (he : Close μ ν r)
    (hs : ∀ p, G₁ p.swap = G₁ p) (h₁ : Rows G₁ μ B) (h₂ : Rows G₁ ν B) :
    |meanPair G₁ μ μ - meanPair G₁ ν ν| ≤ 2*B*r := by
  have h := he.pair h₁
  rw [symmetric_mean (ν := ν) (μ := μ) hs] at h
  have h' := he.pair h₂
  exact (abs_sub_le _ (meanPair G₁ μ ν) _).trans
    ((add_le_add h h').trans_eq (by ring))

theorem velocity_integral (hi : Integrable f) (hp : ∀ᵐ v, 0 ≤ f v) (P : Velocity → ℝ) :
    (∫ v, P v ∂velocityLaw f) = ∫ v, f v * P v := by
  rw [velocityLaw,integral_withDensity_eq_integral_toReal_smul₀
    hi.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with v hv
  rw [ENNReal.toReal_ofReal hv,smul_eq_mul]

theorem close_of_l1 (hi : Integrable f) (hp : ∀ᵐ v, 0 ≤ f v)
    (hj : Integrable g) (hq : ∀ᵐ v, 0 ≤ g v) (hr : (∫ v, |f v-g v|) ≤ r) :
    Close (velocityLaw f) (velocityLaw g) r := by
  intro P B hm hb
  have h₁ := hi.bdd_mul' hm.aestronglyMeasurable (ae_of_all _ hb)
  have h₂ := hj.bdd_mul' hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [velocity_integral hi hp,velocity_integral hj hq,← Real.norm_eq_abs]
  simp_rw [mul_comm _ (P _)]
  rw [← integral_sub h₁ h₂]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have hB := (norm_nonneg _).trans (hb 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hB)
  rw [← integral_const_mul]
  refine integral_mono (h₁.sub h₂).norm ((hi.sub hj).norm.const_mul _) ?_
  intro v
  dsimp only
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _)

end Packets

end FengWangKac.Boltzmann
