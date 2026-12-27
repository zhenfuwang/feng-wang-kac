import FengWangKac.BoltzmannPacketCapped

/-! # Uniform absolute row bounds and product integrability for the weak generator -/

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

structure Rows (G : Pair → ℝ) (μ : Measure Velocity) (B : ℝ) : Prop where
  measurable : Measurable G
  bound : ∀ v : Velocity, Expected μ (fun w => ‖G (v,w)‖) B

theorem Rows.integrable (hG : Rows G₁ μ B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable G₁ (ν.prod μ) := by
  refine (integrable_prod_iff hG.measurable.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun v => (integrable_norm_iff
      (hG.measurable.comp measurable_prodMk_left).aestronglyMeasurable).mp (hG.bound v).integrable,?_⟩
  refine Integrable.of_bound hG.measurable.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B ?_
  exact ae_of_all _ fun v => (Real.norm_of_nonneg
    (integral_nonneg fun w => norm_nonneg (G₁ (v,w)))).le.trans (hG.bound v).le

theorem Rows.row (hG : Rows G₁ μ B) (v : Velocity) : ‖∫ w, G₁ (v,w) ∂μ‖ ≤ B :=
  (norm_integral_le_integral_norm _).trans (hG.bound v).le

def above (G : Pair → ℝ) (p : Pair) := max (G p) 0

theorem above_meas (hm : Measurable G₁) : Measurable (above G₁) := hm.max measurable_const

theorem Rows.above [IsFiniteMeasure μ] (hG : Rows G₁ μ B) (hc : B ≤ C) :
    RowBound (Packets.above G₁) μ C := by
  have hp : Rows (Packets.above G₁) μ B := by
    refine ⟨above_meas hG.measurable,fun v => (hG.bound v).mono
      ((above_meas hG.measurable).comp measurable_prodMk_left).norm (fun _ => norm_nonneg _) ?_⟩
    intro w
    rw [Packets.above,Real.norm_of_nonneg (le_max_right _ _ : 0 ≤ Packets.above G₁ (v,w))]
    exact max_le (le_abs_self _) (abs_nonneg _)
  exact ⟨hp.integrable,fun v => (le_abs_self _).trans ((hp.row v).trans hc)⟩

def rowCost (b : Angular) (γ D : ℝ) := b.betaTwo * potentialCost γ D

theorem rowCost_pos (b : Angular) (γ : ℝ) (hD : 0 ≤ D) :
    0 < rowCost b γ D := mul_pos b.second_pos (potentialCost_pos _ hD)

theorem variation_rows (hc : Capped μ D) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ A) :
    Rows (variation b γ ψ) μ (A * rowCost b γ D) := by
  have ha := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (hA 0)
  have hp := mul_nonneg ha b.second_pos.le
  have hm := variation_meas b γ hd.continuous
  refine ⟨hm,?_⟩
  intro v
  rw [rowCost,← mul_assoc]
  exact ((hc.majorant hγ v).scale hp).mono (hm.norm.comp measurable_prodMk_left)
    (fun _ => norm_nonneg _) (fun w => (variation_norm hb γ hd hA (v,w)).trans
      (mul_le_mul_of_nonneg_left (radial_majorant hγ (v,w)) hp))

end Packets

end FengWangKac.Boltzmann
