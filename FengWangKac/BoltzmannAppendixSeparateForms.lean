import FengWangKac.BoltzmannAppendixSeparateErrors

/-! # Uniform error bound above the relative-speed threshold -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def radialCost (L D₀ : ℝ) := 20*(L*D₀) + 18*D₀^2

theorem radialCost_nonneg (hl : 0 ≤ L) (hd : 0 ≤ D₀) : 0 ≤ radialCost L D₀ := by
  unfold radialCost
  positivity

theorem Site.second_error (h : Site v z₀ θ) (hγ : VerySoft γ) (hw : Weight f c C s A)
    (hd : Separated v z₀ K D₀) (hk : 0 < K) (hg : ScoreSize f (L*√K)) (hl : 0 ≤ L)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |secondError f γ K v ξ η θ z₀| ≤ radialCost L D₀ * totalGain f v z₀ θ := by
  have ht := h.transport_error hd hk.le hg hl hξ hη
  have hx := h.kernel_error hγ hd hk.le hξ hη
  obtain ⟨ha,_,hb⟩ := total_bounds hw v z₀ θ
  have h₀ := mul_le_mul ha ht (abs_nonneg _) (total_nonneg hw _ _ _)
  have h₃ := mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at h₀ h₃
  have h₁ := h.mixed_error hγ hw hd hk.le hg hl hξ hη
  have h₂ := h.mixed_error hγ hw hd hk.le hg hl hη hξ
  rw [secondError,abs_div,abs_of_pos hk,div_le_iff₀ hk,radialCost]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) h₃).trans_eq (by ring))

/-- Both contact forms admit the same comparison, with no K in its coefficient. -/
def Dominated (f : Velocity → ℝ) (C s M : ℝ) (v : Velocity) (x : Spin) (θ Y : ℝ) : Prop :=
  ∃ H, H ≤ 1 + level C s - log (ratio f v x θ) - siteSaving f C s v x θ ∧
    Y ≤ ratio f v x θ * (H+M) + M * f (partner v x)

theorem domination (hw : Weight f c C s A) {Y H X : ℝ}
    (he : Y = ratio f v z₀ θ * H - f (partner v z₀) + X)
    (hp : H ≤ 1 + level C s - log (ratio f v z₀ θ) - siteSaving f C s v z₀ θ)
    (hx : |X| ≤ M * totalGain f v z₀ θ) :
    Dominated f C s M v z₀ θ Y := by
  refine ⟨H,hp,?_⟩
  rw [totalGain] at hx
  linarith only [he,(le_abs_self _).trans hx,hw.pos (partner v z₀)]

theorem Site.first_dominated (h : Site v z₀ θ) (hγ : VerySoft γ) (hw : Weight f c C s A)
    (hd : Separated v z₀ K D₀) (hd₀ : 0 ≤ D₀) (ha : SlopeTouch f C s K v ξ) :
    Dominated f C s (radialCost (jetScale c C s A) D₀) v z₀ θ (firstForm f γ K v ξ θ z₀) := by
  have hk := zero_lt_one.trans_le ha.one
  have hl := zero_le_one.trans (scale_one hw)
  have he := h.first_error hγ hw hd hk (score_size hw ha.cap hk.le) ha.unit
  refine domination hw (H := firstBracket f K θ z₀.2 v (post v z₀ θ) (other v z₀ θ) ξ)
    (X := firstError f γ K v ξ θ z₀) rfl (first_principal hw ha h.angle _ _ _) (he.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (total_nonneg hw _ _ _)
  rw [radialCost]
  linarith only [mul_nonneg hl hd₀,sq_nonneg D₀]

theorem Site.second_dominated (h : Site v z₀ θ) (hγ : VerySoft γ) (hw : Weight f c C s A)
    (hd : Separated v z₀ K D₀) (ha : BendTouch f C s K v ξ η) :
    Dominated f C s (radialCost (jetScale c C s A) D₀) v z₀ θ (secondForm f γ K v ξ η θ z₀) := by
  have hk := zero_lt_one.trans_le ha.one
  have hl := zero_le_one.trans (scale_one hw)
  exact domination hw (H := secondBracket f K θ z₀.2 v (post v z₀ θ) (other v z₀ θ) ξ η)
    (X := secondError f γ K v ξ η θ z₀) rfl (second_principal hw ha h.angle _ _ _)
    (h.second_error hγ hw hd hk (score_size hw ha.gradient hk.le) hl ha.left ha.right)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
