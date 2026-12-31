import FengWangKac.BoltzmannRightPeakSelection

/-! # Small one-sided weak height forces supercritical improvement of the mass exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

theorem growth (P₂ : Powers γ ν₀ A) (ht : s < T) (hg : PositiveDensity g) (hd : Density g)
    (hb : ∀ r > 0, ∀ w, ratio P₂ r T s r (massRatio f g w r) ≤ B) :
    ∃ K, CapMass.Growth g 0 K (2+P₂.p) := by
  have hh := duration_pos ht A
  have hu := unit_pos f
  refine ⟨exp 1 * unitSize f * (B/duration A T s),fun r hr _ _ => CapMass.peak_le fun w => ?_⟩
  have hm := Backward.mass_le hg hr le_rfl w
  rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall,
    ratio_id f g w hr] at hm
  have hx := hb r hr w
  rw [ratio,max_self,div_le_iff₀ (by positivity),← le_div_iff₀' hh] at hx
  refine ((CapMass.sample_ball hd hr w).trans hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx hu.le) (sq_nonneg r)) (exp_pos _).le).trans_eq ?_
  rw [Real.rpow_add hr,Real.rpow_two]
  ring

theorem improve (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : Witness u A s T ε Z₁) (hs : 0 ≤ s) (hT : s < T)
    (hK : 0 < K) (hε : ε ≤ K) (hε' : ε < small^A*K)
    (hc : rate b f P₂*K ≤ 1/4) :
    ∃ L, CapMass.Growth (u s) 0 L (2+P₂.p) := by
  refine growth (f := f) (B := 2*threshold A s T K) P₂ hT (hf _ hs) (hl.density _ hs) ?_
  intro r hr w
  by_contra! hh
  obtain ⟨_,_,_,_,_,X,hx,_,_,hi⟩ := selection hl hf P₂ hb h hs hK hε hε' hr
    ⟨le_rfl,hT⟩ hr hh
  exact hi.not_ge ((mul_le_of_le_one_right (mul_nonneg (rate_nn b f P₂) hK.le)
    (Real.rpow_le_one hx.1.le hx.2 (sub_nonneg.mpr P₂.high.le))).trans hc)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
