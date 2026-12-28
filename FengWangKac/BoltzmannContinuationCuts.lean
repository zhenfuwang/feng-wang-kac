import FengWangKac.BoltzmannContinuationComparison

/-! # A fixed fraction of mass contributes above the angular scale of a peak -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

structure Cuts (K B R A : ℝ) : Prop where
  radius : 0 < R
  angular : 0 < A
  tail : 4*(K+B) ≤ R^2
  image : 256*R*B ≤ A^3

theorem cuts (K B : ℝ) : ∃ R A : ℝ, Cuts K B R A := by
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop (4*(K+B))))).exists
  obtain ⟨A,ha,hA⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_ge_atTop (256*R*B)))).exists
  exact ⟨R,A,hr,ha,hR,hA⟩

theorem Cuts.errors (h : Cuts K B R A) (hM : 0 < M) (hs : FoldAngle s) (ha : A/M ≤ s) :
    (1/R^2) * (K+B) + (8*R/M^3) * ((tan (s/2)^3)⁻¹ * B) ≤ 1/2 := by
  have hR := h.radius
  have ht : 0 < tan (s/2) := by linarith [tan_lower hs,hs.1]
  have he : A ≤ 2*M*tan (s/2) := by
    linarith only [(div_le_iff₀ hM).mp ha,mul_le_mul_of_nonneg_left (tan_lower hs) hM.le]
  have ht' := h.image.trans (pow_le_pow_left₀ h.angular.le he 3)
  rw [show (1:ℝ)/2 = 1/4+1/4 by norm_num]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h.tail]
  · field_simp
    linarith only [ht']

def damping (R : ℝ) := (4*(1+R)^3)⁻¹

theorem damping_pos (hR : 0 < R) : 0 < damping R := by unfold damping; positivity

theorem Cuts.lower (h : Cuts K B R A) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B) (ha : A/f v ≤ s) :
    damping R * f v / bracket v^3 ≤ deficit γ f v s := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hR := h.radius
  have hi : 1/2 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s := by
    linarith only [comparison hγ hs hR hf hc hm hk hb,h.errors hp hs ha]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hi
  unfold damping
  field_simp
  linarith only [hi]

end Continuation

end FengWangKac.Boltzmann
