import FengWangKac.BoltzmannRadialTraceTravel

/-! # Persistence without a strict margin and uniform vanishing under a finite weak norm -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

/-- Uniform little-o loss on each bounded multiple of the natural
time scale, including the borderline spherical gap. -/
theorem persist (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : Powers γ ν₀ A)
    (hT : 0 ≤ T) (hH : 0 < H) (hc : 0 < c) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ s t : ℝ,
      0 ≤ s → s ≤ t → t ≤ T → t-s ≤ H*r^A → ∀ ξ : Velocity,
      Backward.average (u s) ξ r ≤ Backward.average (u t) ξ r + c*r^2 := by
  obtain ⟨k,hk,h⟩ := RadialTrace.travel hl hf hb P₂ (show 0 < (c/2)/H by positivity)
  obtain ⟨d,hd,hb'⟩ := short S φ hT (show 0 < (c/2)/k by positivity)
  obtain ⟨r₀,hr₀,hr⟩ := radius_for P₂.pos hH hd
  refine ⟨r₀,hr₀,fun r hr' s t hs hst ht hτ ξ => ?_⟩
  have hw := hb' s t hs hst ht (hτ.trans_lt (hr r hr'))
  have hm := ((lt_div_iff₀' hk).mp hw).le
  have hu := (add_le_add hm (div_mul_cancel₀ (c/2) hH.ne').le).trans_eq (add_halves c)
  exact (h s t hs hst r hr'.1 H hτ ξ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))

theorem vanishing (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : Powers γ ν₀ A)
    (h : Witness u A s T ε Z₁) (hs : 0 ≤ s)
    (ht : s < T) (hT : T₀ < T) : Vanishing f u s T₀ := by
  intro c hc
  obtain ⟨H,hH,_,he⟩ := wait_factor (mul_pos small_pos hc) ε A
  obtain ⟨d,hd,hd'⟩ := radius_for P₂.pos hH (sub_pos.mpr hT)
  obtain ⟨R,hR,hR'⟩ := RadialTrace.persist hl hf hb P₂ (hs.trans ht.le) hH (half_pos hc)
  refine ⟨min d R,lt_min hd hR,fun r hr t hy ξ => ?_⟩
  have hr' := lt_min_iff.mp hr.2
  have hw : t+H*r^A ≤ T := by
    linarith only [hy.2,hd' _ ⟨hr.1,hr'.1⟩]
  obtain ⟨τ,hτ,hu⟩ := h.select P₂.pos (mul_pos small_pos hc) hr.1 hH he hy.1 hw
  have ht₀ := hs.trans hy.1
  have hm := hR' r ⟨hr.1,hr'.2⟩ t τ ht₀ hτ.1.le (hτ.2.trans hw)
    (by linarith only [hτ.2]) ξ
  rw [show RightPeak.small*c/r = RightPeak.small/(r/c) by field_simp] at hu
  have hq := RightPeak.sample (hl.density _ (ht₀.trans hτ.1.le)) hr.1 hc hu ξ
  have hv := unit_pos f
  have hr₁ := hr.1
  change _ / _ ≤ _
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ c*r^2 := hm.trans (by nlinarith only [hq,mul_nonneg hc.le (sq_nonneg r)])
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg r) (unit_one _)) hc.le

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
